/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves5
public import LeanPool.SunFourSquareCubic.A273568QuadLayers5

/-! # Quad Cut5r1x0 -/

@[expose] public section

namespace Sun273568.Quad.Prune5
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut5r1x0_cuts_t0` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t0 : List Nat :=
  [5978705, 2298403, 4595116, 2333067, 631360, 534979]
/-- Ordered certificate data `quadCut5r1x0_cuts_t1` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t1 : List Nat :=
  [199046, 264582, 723334, 1317254, 3873158, 776742, 776774, 232009, 297348, 561571, 562595,
    562274, 560685, 4563235, 2459017, 2468265, 2426152, 689768, 4563338, 2805352, 2459241,
    2459244, 2464364, 5742915, 2427300, 1747240, 729411, 5611747, 1115430, 3512710, 2630022,
    2633094, 2633318, 3515782, 3878278, 3840614, 696643, 2365766, 1317258, 3512714, 1743466,
    303596, 369132, 2565670, 2459108, 656932, 2802278, 3835209, 2761126, 2754081, 2754093, 493121,
    689729, 1719873, 1757761, 3507793, 2764369, 4392481, 3835425, 662054, 5904966, 367180,
    3812944, 5904977, 4903505, 5951905, 1743275, 1317292, 2528783, 5952033, 4392493, 2786861,
    4856397, 4889165, 4903501, 1755361, 704068, 656942, 3835233, 1747073, 2795873, 3854689,
    1747300, 709195, 2806187, 591143, 2796768, 2463200, 705956, 693728, 699885, 328032, 1450211,
    3876390, 367174, 3704401, 563745]
/-- Ordered certificate data `quadCut5r1x0_cuts_t2` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t2 : List Nat :=
  [4695394, 1549730, 2791777, 501250, 697858, 3876363, 3843597, 2829867, 775718, 592163, 165387,
    698465, 1742945, 334211, 1747459, 534819, 2697705, 333316, 404608, 2757101, 2425060, 198818,
    1776201]
/-- Ordered certificate data `quadCut5r1x0_cuts_t3` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t3 : List Nat :=
  [627238, 495147, 1612321, 4751917, 465441, 4850221, 2658854, 561574, 738531, 6004198, 2704937,
    562633, 567754, 4899142, 595403, 2758093, 1183308, 659021, 1708613, 594274, 462017, 707081,
    706094, 705996]
/-- Ordered certificate data `quadCut5r1x0_cuts_t4` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t4 : List Nat := [4529763,5578342,567625,427296,3710530]
/-- Ordered certificate data `quadCut5r1x0_cuts_t5` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t5 : List Nat :=
  [471360, 564769, 1115751, 3809703, 5943623, 2765159, 504231, 1618346, 1452394, 1452458, 3846570,
    1452459, 689344]
/-- Ordered certificate data `quadCut5r1x0_cuts_t6` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t6 : List Nat :=
  [631371, 2662885, 434528, 434496, 598369, 2564417, 739918, 2363753, 2363721, 4460906, 1486118,
    430409, 2691401, 2700617, 1181033, 4457833, 364905, 369001, 437734, 1486313, 437830, 3583567,
    538176, 568911, 5677546, 1645068, 3885648, 607822]
/-- Ordered certificate data `quadCut5r1x0_cuts_t7` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t7 : List Nat :=
  [595303, 1648834, 2819618, 568913, 5965350, 3888721, 3879494, 2829905, 2688546, 2804258,
    2837026, 2825766, 1791536, 725189, 2802217, 1708623, 2789860, 3849707, 3280356, 2788836,
    1554925, 701896, 498114, 1149441, 2788878, 236098, 231714, 695840, 5714240, 1453382]
/-- Ordered certificate data `quadCut5r1x0_cuts_t8` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t8 : List Nat :=
  [1746081, 2660933, 729681, 5806657, 2704977, 3718689, 3711569, 2654785, 2792005, 2803269,
    2804293, 1656434, 560193, 690432, 2869834, 2690435, 3280259, 2691459, 1487308, 3748232,
    1674796, 590407, 1548577, 4699431, 394661, 604587, 2691693, 164165, 33317, 1217126]
/-- Ordered certificate data `quadCut5r1x0_cuts_t9` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t9 : List Nat :=
  [2829698, 667176, 467329, 5713289, 467489, 3613228, 470311, 768551, 729644, 265544, 3509576,
    368968, 1515841, 462153, 3837257, 3848521, 1515914, 4558120, 1248584, 4561224, 3509577,
    2534694, 706093, 699654, 470279, 1738351, 2803313, 742957]
/-- Ordered certificate data `quadCut5r1x0_cuts_t10` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t10 : List Nat :=
  [505127, 721478, 1250816, 2735360, 5848352, 504256, 1785289, 1549608, 1549768, 1549769, 3751369,
    3780032, 596193]
/-- Ordered certificate data `quadCut5r1x0_cuts_t11` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t11 : List Nat := [5538305,4489732,730441,465223,3867173]
/-- Ordered certificate data `quadCut5r1x0_cuts_t12` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t12 : List Nat :=
  [659009, 397896, 1771078, 4922958, 427590, 4824654, 2821697, 724417, 738432, 4966689, 5767553,
    723370, 2840138, 730537, 430273, 690600, 691461, 1674786, 2722253, 627246, 1183279, 739917,
    707178, 739821]
/-- Ordered certificate data `quadCut5r1x0_cuts_t13` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t13 : List Nat :=
  [4598021, 1452485, 2688262, 2662984, 404069, 600677, 3713640, 3746414, 297571, 2794890, 763204,
    599236, 1648228, 1639620, 296420, 606785, 199272, 693572, 2399328, 499939, 3771852, 165026,
    1607210]
/-- Ordered certificate data `quadCut5r1x0_cuts_t14` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t14 : List Nat :=
  [723396, 724420, 723108, 725582, 165345, 1410529, 3704289, 366049, 562657, 573985, 164394,
    574017, 333283, 592263, 739779, 598476, 4835886, 2361735, 596518, 1690150, 1755328, 3743968,
    1647811, 694592, 602659, 2731457, 3787014, 4835782, 2738632, 1639880, 641576, 4785710,
    4818478, 4392518, 2726470, 5867089, 1647875, 2696454, 3741958, 3742278, 5884497, 4835910,
    5441102, 2693710, 2726478, 624193, 629325, 399910, 1684006, 2366033, 2728529, 1410542,
    5867041, 263727, 2558572, 2728561, 629315, 2693449, 1410537, 3737089, 2869761, 1639945,
    2360847, 2458913, 3409377, 3482081, 3711457, 369132, 371180, 2533953, 2365827, 601380,
    1250625, 2859489, 2862561, 3409385, 5612009, 2859521, 2771467, 4563072, 568612, 5611844,
    2400714, 3447146, 1647978, 2397635, 5647652, 2365930, 2365962, 596491, 2365967, 302343,
    1551488, 722502, 263713, 2824785, 3713601]
/-- Ordered certificate data `quadCut5r1x0_cuts_t15` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t15 : List Nat :=
  [2197060, 5813841, 2130408, 4686318, 763300, 667175]
/-- Ordered certificate data `quadCut5r1x0_cuts_t16` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t16 : List Nat :=
  [2663489, 3810561, 564814, 2694734, 1746177, 332267, 2697707, 3885547, 737771, 4918822, 3872294,
    737835, 2828781, 3877291, 332399, 297318, 4917606, 1779046, 4920806, 2696554, 2832811, 705002,
    3917126, 2873770, 5982794, 704079, 3899713, 754241, 3834447, 505125, 505349, 636421, 4832773,
    2602505, 471170, 2598181, 2663881, 3716617, 2670089, 1683970, 3783973, 469606, 2566340,
    670148, 1549765, 1549769, 3735809, 707144, 590408, 623073, 772685, 693738, 2594278, 1777062,
    2692586, 3872070, 2823658, 739818]
/-- Ordered certificate data `quadCut5r1x0_cuts_t17` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t17 : List Nat :=
  [2663618, 296226, 296228, 3507492, 3476577, 633187, 4526561, 731617, 633315, 2468331, 633323,
    2829803, 3478625, 2533866, 2665965, 3476833, 363947, 2828650, 2828778, 3810721, 666026,
    4565412, 1384875, 3512710, 4561092, 1415430, 1584390, 1743208, 4561156, 4462948, 2597220,
    4856230, 3411371, 331169, 2428331, 2592097, 2637253, 2637029, 3651813, 3684581, 3718597,
    2565575, 501191, 2603463, 566729, 2536002, 735681, 501189, 735687, 1785287, 2831937, 232042]
/-- Ordered certificate data `quadCut5r1x0_cuts_t18` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t18 : List Nat :=
  [2396356, 664836, 664964, 4492678, 566662, 2400648, 2662792, 664968, 2394308, 2565513, 2826700,
    3444998, 266696, 3712296, 2663817, 2828449, 334147, 334149, 3414339, 2501891, 4818369,
    1418696, 632265, 5546435, 2494726, 299462, 2396616, 3510728, 4556035, 4457827, 3779014,
    4457569, 1639784, 1312097, 1810785, 3409377, 2863522, 3911744, 2535840, 2669094, 1618336,
    570784, 3879330, 570790, 2603557, 731562, 2535488, 2864192, 403872, 2533792, 403874, 164361]
/-- Ordered certificate data `quadCut5r1x0_cuts_t19` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t19 : List Nat :=
  [298376, 2794888, 3851656, 771464, 3705409, 4756033, 771656, 3712460, 3712456, 298508, 333057,
    4756737, 1616129, 4753793, 2795816, 2667976, 3877061, 3778918, 721453, 2785837, 1648998,
    2671049, 3883297, 3677478, 532006, 3743276, 602668, 4900393, 772489, 2828714, 435713, 2568810,
    2532449, 504995, 2500930, 4862562, 1719909, 2830954, 3881578, 1452450, 636323, 1452458,
    3813698, 471362, 471650, 670306, 2787721, 1606081, 2492801, 3705121, 2656649, 705929, 592265,
    705070, 662918, 3841382, 695851, 707115]
/-- Ordered certificate data `quadCut5r1x0_cuts_t20` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t20 : List Nat :=
  [2396616, 730665, 2396744, 2820386, 3870145, 134734, 2565673, 4930089, 1779246, 727301, 730368,
    462182, 506278, 2559526, 331307, 3608107, 2821675, 3615275, 3877419, 2832939, 2566701,
    3877423, 3870246, 3870054, 329062, 2427238, 2820710, 4932198, 5772902, 2329004, 526764,
    3677612, 5980486, 4663554, 2500098, 2729474, 2732546, 1548741, 533765, 1581509, 3379714,
    2396674, 492997, 525765, 493125, 493134, 337157, 5777669, 269772, 5479014, 3873382, 2825830,
    4461095, 5477990, 1773798, 2331238, 5773926, 5969222, 168550, 201318, 266865]
/-- Ordered certificate data `quadCut5r1x0_cuts_t21` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t21 : List Nat :=
  [1608072, 1656356, 2738731, 4525409, 167329, 331169, 2430369, 724395, 731563, 1381857, 2430445,
    2823661, 5974509, 4361569, 2430305, 3877441, 731723, 3877455, 2828778, 2756010, 5908906,
    2828650, 560545, 2664865, 633323, 740843, 3870053, 3516907, 732651, 329280, 1686049, 539233,
    331243, 1347147, 5410379, 2434625, 2692417, 2430529, 4525645, 4527688, 532707, 2637029,
    2854283, 2630115, 1543653, 1588709, 4596199, 4694503, 3678695, 401900, 500204, 4689509,
    3673701, 1552999, 4689516, 5747308, 4698735, 2434402, 402786, 763241, 5644716, 2863532,
    397602, 402722, 402793, 397794, 1446377, 337353, 403915, 599394, 371169, 669253]
/-- Ordered certificate data `quadCut5r1x0_cuts_t22` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t22 : List Nat :=
  [4493574, 1345926, 133574, 2394566, 299462, 561608, 566728, 2394572, 2656716, 5809612, 5376262,
    2394374, 3712550, 566824, 3712556, 2663817, 2724297, 5875145, 3712296, 725446, 2827718,
    664968, 673160, 3707138, 3449224, 565640, 301607, 1775083, 1791555, 2806344, 4327976, 4491819,
    4493870, 2434598, 2787622, 2394662, 1380904, 299400, 767494, 1717830, 3911744, 765056, 698629,
    534856, 4599168, 4697472, 3911040, 1446274, 1814914, 2862468, 404972, 503276, 1552896,
    4592130, 3904002, 4698636, 4592143, 4698639, 494981, 502085, 1543562, 494917, 337322, 2626024,
    2434309, 502021, 502088, 501160, 5746158, 2637294, 303494, 637474]
/-- Ordered certificate data `quadCut5r1x0_cuts_t23` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_t23 : List Nat :=
  [430337, 438721, 2527809, 299592, 3576392, 2658888, 3581512, 3712584, 2668104, 3712588, 2532942,
    3707457, 3707137, 2397441, 301313, 2659841, 6014465, 5999105, 2428331, 2428459, 567882,
    2659653, 3707302, 134701, 2533962, 4765258, 1616461, 558434, 567655, 4965665, 2261486,
    2851310, 759278, 4629861, 2599525, 3244645, 337250, 6006114, 764258, 1813922, 2763365,
    2768485, 1453474, 2428517, 399778, 760226, 399906, 399917, 4227585, 4260353, 2654721, 3704321,
    5998081, 1608736, 5802273, 2195969, 99841, 100865, 4558400, 364112, 360941]

private theorem ok_t0 : validCell 20 24 moves L1 L2 0 0 quadCut5r1x0_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 20 24 moves L1 L2 0 1 quadCut5r1x0_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 20 24 moves L1 L2 0 2 quadCut5r1x0_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 20 24 moves L1 L2 0 3 quadCut5r1x0_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 20 24 moves L1 L2 0 4 quadCut5r1x0_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 20 24 moves L1 L2 0 5 quadCut5r1x0_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 20 24 moves L1 L2 0 6 quadCut5r1x0_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 20 24 moves L1 L2 0 7 quadCut5r1x0_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 20 24 moves L1 L2 0 8 quadCut5r1x0_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 20 24 moves L1 L2 0 9 quadCut5r1x0_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 20 24 moves L1 L2 0 10 quadCut5r1x0_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 20 24 moves L1 L2 0 11 quadCut5r1x0_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 20 24 moves L1 L2 0 12 quadCut5r1x0_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 20 24 moves L1 L2 0 13 quadCut5r1x0_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 20 24 moves L1 L2 0 14 quadCut5r1x0_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 20 24 moves L1 L2 0 15 quadCut5r1x0_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 20 24 moves L1 L2 0 16 quadCut5r1x0_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 20 24 moves L1 L2 0 17 quadCut5r1x0_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 20 24 moves L1 L2 0 18 quadCut5r1x0_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 20 24 moves L1 L2 0 19 quadCut5r1x0_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 20 24 moves L1 L2 0 20 quadCut5r1x0_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 20 24 moves L1 L2 0 21 quadCut5r1x0_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 20 24 moves L1 L2 0 22 quadCut5r1x0_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 20 24 moves L1 L2 0 23 quadCut5r1x0_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r1x0_cuts_r1_x0` for the quad cut5r1x0 case. -/
noncomputable def quadCut5r1x0_cuts_r1_x0 : List (List Nat) :=
  [quadCut5r1x0_cuts_t0, quadCut5r1x0_cuts_t1, quadCut5r1x0_cuts_t2, quadCut5r1x0_cuts_t3,
    quadCut5r1x0_cuts_t4, quadCut5r1x0_cuts_t5, quadCut5r1x0_cuts_t6, quadCut5r1x0_cuts_t7,
    quadCut5r1x0_cuts_t8, quadCut5r1x0_cuts_t9,
    quadCut5r1x0_cuts_t10, quadCut5r1x0_cuts_t11, quadCut5r1x0_cuts_t12, quadCut5r1x0_cuts_t13,
      quadCut5r1x0_cuts_t14, quadCut5r1x0_cuts_t15, quadCut5r1x0_cuts_t16, quadCut5r1x0_cuts_t17,
      quadCut5r1x0_cuts_t18,
    quadCut5r1x0_cuts_t19, quadCut5r1x0_cuts_t20, quadCut5r1x0_cuts_t21, quadCut5r1x0_cuts_t22,
      quadCut5r1x0_cuts_t23]

theorem cut_r1_x0 : validRepRound 20 24 moves L1 L2 0 quadCut5r1x0_cuts_r1_x0 = true := by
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

end Sun273568.Quad.Prune5
