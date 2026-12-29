/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x6 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x6_cuts_t0` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t0 : List Nat :=
  [3638758, 2804073, 234979, 2967909, 2975077, 878059, 4916651, 3882507, 2736652, 2361863,
    3879266, 2938944, 5024160, 567520, 5023968, 2011362, 4118784, 2015495, 5036449, 5024167,
    1780136, 403943, 537063, 569831, 819691, 2024871, 2009512, 733505, 2634177, 1314181, 506246,
    562535, 4075968, 824807]
/-- Ordered certificate data `quadCut3r1x6_cuts_t1` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t1 : List Nat :=
  [1738211, 2801861, 3016996, 918822, 819680, 229922, 2654754, 2820388, 4063396, 557285, 1706273,
    3031332, 229669, 688421, 819495]
/-- Ordered certificate data `quadCut3r1x6_cuts_t2` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t2 : List Nat :=
  [266691, 802177, 2907521, 3606028, 470540, 364040, 834051, 837121, 865632, 2891873, 668000]
/-- Ordered certificate data `quadCut3r1x6_cuts_t3` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t3 : List Nat :=
  [2689184, 707077, 689349, 1640928, 2689509, 742917, 363914, 132481, 2459009, 2462081, 2459015,
    435684, 4107746]
/-- Ordered certificate data `quadCut3r1x6_cuts_t4` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t4 : List Nat := [4863369,430208,331940]
/-- Ordered certificate data `quadCut3r1x6_cuts_t5` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t5 : List Nat := [951492,269671,2531687,3444898,826695,1640644]
/-- Ordered certificate data `quadCut3r1x6_cuts_t6` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t6 : List Nat := [633027,332006,5066218]
/-- Ordered certificate data `quadCut3r1x6_cuts_t7` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t7 : List Nat := [2726309,918724,301477,3480802,763269,1444036]
/-- Ordered certificate data `quadCut3r1x6_cuts_t8` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t8 : List Nat :=
  [706912, 1857027, 1857037, 265728, 937377, 736448, 696839, 2799111, 675341, 943532, 1689925,
    2589089, 505281, 3637674, 1688999, 1953191, 4825516, 434626, 2365896, 2595332, 836961, 557415,
    918988, 721387, 840065, 1442347, 2931843, 3783811, 1936707, 2195882, 332128, 1588740, 2885092,
    806372, 884929, 1946817, 910368, 843136, 6185450, 668865, 905409, 843137]
/-- Ordered certificate data `quadCut3r1x6_cuts_t9` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t9 : List Nat :=
  [2465024, 3543136, 733537, 3481096, 2888064, 4916641, 4982188, 809382, 722049, 722113, 787846,
    4928705, 972996, 733540, 3875174, 4927908, 601185, 732321, 1444291, 1451433, 361857, 2884993,
    800129, 335110, 335270, 4529576, 335366, 469512, 335042, 5810371, 2986306, 1620419, 5476768,
    3975264, 1891424, 721089, 3070246, 655585, 733473, 3571905, 917799]
/-- Ordered certificate data `quadCut3r1x6_cuts_t10` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t10 : List Nat :=
  [897443, 1956395, 1956384, 640257, 2657633, 2657675, 1553765, 1750373, 4626794, 628994, 3414472,
    2662950, 951624, 769441, 495013, 789929, 875841, 1641997, 2868416, 3716288, 1737088, 2195851,
    197155, 963937, 803971, 891429, 3001893, 865835, 974186, 1487239, 332195, 1620518, 775265,
    691329, 1756289, 873601, 843073, 871553, 843075, 6216073, 2819366, 734502]
/-- Ordered certificate data `quadCut3r1x6_cuts_t11` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t11 : List Nat :=
  [740673, 2819393, 2697312, 165185, 2828611, 1640704, 1646059, 791777, 398368, 787585, 942276,
    722244, 809316, 4999526, 3938724, 805281, 805286, 787649, 5000321, 4982113, 4916586, 3445294,
    2397635, 2795906, 299460, 299364, 4493771, 299556, 528942, 5738624, 299138, 1588480, 4531555,
    2855008, 1891424, 3771521, 855201, 789633, 805345, 3039716, 953829]
/-- Ordered certificate data `quadCut3r1x6_cuts_t12` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t12 : List Nat :=
  [334080, 769569, 675235, 738625, 2939201, 3671594, 529962, 164398, 770592, 870819, 2824224]
/-- Ordered certificate data `quadCut3r1x6_cuts_t13` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t13 : List Nat :=
  [897575, 909863, 2492643, 1444131, 2492711, 885988, 630054, 164234, 2262337, 329025, 2430273,
    2262341, 4068642]
/-- Ordered certificate data `quadCut3r1x6_cuts_t14` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t14 : List Nat :=
  [2569770, 4982187, 3950125, 2765223, 2871719, 774569, 369952, 4043245, 3704100, 3951010,
    3955810, 4952419, 495779, 4952227, 1984674, 6053217, 4952421, 4088259, 1980869, 1839563,
    594213, 604453, 605477, 757161, 1989989, 1970635, 2296357, 805249, 2701569, 4114691, 503205,
    765221, 573764, 1245511]
/-- Ordered certificate data `quadCut3r1x6_cuts_t15` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t15 : List Nat :=
  [951780, 3049958, 1934624, 2996452, 757027, 298498, 2592258, 2886118, 1903073, 757221, 494821,
    4099302, 3062246, 298471, 888295]
/-- Ordered certificate data `quadCut3r1x6_cuts_t16` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t16 : List Nat :=
  [2431525, 6107683, 371203, 4530723, 4596259, 2628129, 530464, 530976, 2632224, 862757, 2961967,
    329251, 394787, 895523, 4043299, 1419427, 886313, 3550659, 868911, 6206944, 6206528, 5158370,
    6209006, 950368, 6206976, 6206978, 6209039, 5715074, 3549347, 2732195, 403939, 2501157,
    404015, 2623982, 3677678, 1517102, 540175, 887277, 898575, 900623, 1554990, 1588783, 367118,
    4594222, 3550467, 404936, 2501160, 966144, 3055714, 971238, 2359424, 3904900, 3671530, 759236,
    3915212, 3675364, 2622948]
/-- Ordered certificate data `quadCut3r1x6_cuts_t17` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t17 : List Nat :=
  [950401, 893315, 2499107, 6103585, 6107682, 368737, 734593, 3580291, 3777059, 1316396, 628268,
    5641774, 2954798, 3574147, 1383682, 5081475, 428163, 3770531, 904547, 2525572, 902371, 624995,
    887179, 887243, 624997, 2591173, 918978, 919010, 918980, 3016164, 2261156, 592068, 458981,
    572934]
/-- Ordered certificate data `quadCut3r1x6_cuts_t18` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t18 : List Nat :=
  [1679811, 2730531, 2426403, 1313219, 4819395, 2433571, 4825635, 267822, 628270, 857646, 631342,
    2957870, 871982, 401967, 1384899, 1681859, 2798754, 1610017, 975968, 399683, 3067331, 399907,
    399914, 904643, 4090315, 3770531, 860289, 565412, 860324, 2952452, 4002980, 5051812, 2954661]
/-- Ordered certificate data `quadCut3r1x6_cuts_t19` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t19 : List Nat :=
  [899620, 2392455, 4105445, 623045, 932385, 167203, 360833, 2466182, 1346951, 2461062]
/-- Ordered certificate data `quadCut3r1x6_cuts_t20` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t20 : List Nat :=
  [4622592, 2527744, 437768, 596489, 2229760, 1247488, 1480960, 2298368, 4626944, 432648, 2759176,
    669192, 1249536, 1478912, 367112, 667144, 941152, 3028224, 598400, 598528, 598540, 701696,
    3068328, 3573984, 3001570, 1550817, 497894, 661734, 661697, 2752966, 3812582, 4861286,
    2764135]
/-- Ordered certificate data `quadCut3r1x6_cuts_t21` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t21 : List Nat :=
  [705030, 429319, 967169, 2329925, 3022053, 360928, 2261316, 167233, 2299204, 1278277]
/-- Ordered certificate data `quadCut3r1x6_cuts_t22` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t22 : List Nat :=
  [3740928, 692736, 3852800, 1216736, 689679, 132608, 591360, 2564609, 2560515, 659975, 2771465,
    2363911, 5444096, 4790784, 467041, 467459, 168480, 5917184, 670217, 6180131, 6179938, 5131554,
    6178088, 920672, 6180386, 6180387, 6178345, 4833474, 3739872, 2700512, 594208, 2691591,
    594441, 2558248, 3613992, 1580552, 571945, 690537, 1622536, 1620489, 706089, 708137, 4792840,
    267816, 3741120, 595400, 2691598, 3020864, 935459, 2557321, 830726, 2567365, 2557222, 2934088,
    3976518, 2297027, 944420]
/-- Ordered certificate data `quadCut3r1x6_cuts_t23` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_t23 : List Nat :=
  [2693632, 5844488, 2764296, 3770688, 3774784, 1415690, 5904897, 201760, 694592, 3578368, 437770,
    806209, 5917186, 920769, 4884800, 624832, 3573984, 2722118, 701856, 703648, 428448, 690600,
    690602, 2656519, 428455, 1348034, 951558, 3048742, 951554, 951586, 572964, 2460902, 395460,
    527589]

private theorem ok_t0 : validCell 18 30 moves L1 L2 6 0 quadCut3r1x6_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 6 1 quadCut3r1x6_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 6 2 quadCut3r1x6_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 6 3 quadCut3r1x6_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 6 4 quadCut3r1x6_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 6 5 quadCut3r1x6_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 6 6 quadCut3r1x6_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 6 7 quadCut3r1x6_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 6 8 quadCut3r1x6_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 6 9 quadCut3r1x6_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 6 10 quadCut3r1x6_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 6 11 quadCut3r1x6_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 6 12 quadCut3r1x6_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 6 13 quadCut3r1x6_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 6 14 quadCut3r1x6_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 6 15 quadCut3r1x6_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 6 16 quadCut3r1x6_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 6 17 quadCut3r1x6_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 6 18 quadCut3r1x6_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 6 19 quadCut3r1x6_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 6 20 quadCut3r1x6_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 6 21 quadCut3r1x6_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 6 22 quadCut3r1x6_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 6 23 quadCut3r1x6_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x6_cuts_r1_x6` for the quad cut3r1x6 case. -/
noncomputable def quadCut3r1x6_cuts_r1_x6 : List (List Nat) :=
  [quadCut3r1x6_cuts_t0, quadCut3r1x6_cuts_t1, quadCut3r1x6_cuts_t2, quadCut3r1x6_cuts_t3,
    quadCut3r1x6_cuts_t4, quadCut3r1x6_cuts_t5, quadCut3r1x6_cuts_t6, quadCut3r1x6_cuts_t7,
    quadCut3r1x6_cuts_t8, quadCut3r1x6_cuts_t9,
    quadCut3r1x6_cuts_t10, quadCut3r1x6_cuts_t11, quadCut3r1x6_cuts_t12, quadCut3r1x6_cuts_t13,
      quadCut3r1x6_cuts_t14, quadCut3r1x6_cuts_t15, quadCut3r1x6_cuts_t16, quadCut3r1x6_cuts_t17,
      quadCut3r1x6_cuts_t18,
    quadCut3r1x6_cuts_t19, quadCut3r1x6_cuts_t20, quadCut3r1x6_cuts_t21, quadCut3r1x6_cuts_t22,
      quadCut3r1x6_cuts_t23]

theorem cut_r1_x6 : validRepRound 18 30 moves L1 L2 6 quadCut3r1x6_cuts_r1_x6 = true := by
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
