/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r2x1 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut6r2x1_cuts_t0` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t0 : List Nat :=
  [792869, 4037895, 67117, 633345, 1681793, 3901009, 3868993, 2973217, 4927911, 2491949]
/-- Ordered certificate data `quadCut6r2x1_cuts_t1` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t1 : List Nat :=
  [692679, 4827745, 1282176, 1409474, 1315302, 2330948, 688578, 2956804, 4883904, 3605696,
    3841440, 695744, 327905, 590049, 3008775, 2468199, 665959, 2162753, 327745, 2426945, 721121,
    1779937, 2762978, 2427233, 2427234, 665954, 371041, 362923, 2468065, 2698465, 2983175, 906860,
    3778945, 3778947, 5571171, 4827747, 2730604, 1756780, 1756769, 229600, 4040967, 2825441,
    2427240, 656647, 362849, 3773827, 332385, 3314019]
/-- Ordered certificate data `quadCut6r2x1_cuts_t2` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t2 : List Nat := [732737,4695621,803330,5341795]
/-- Ordered certificate data `quadCut6r2x1_cuts_t3` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t3 : List Nat :=
  [1348074, 1652204, 3847660, 692783, 2799151, 3847649, 2891904, 2802145, 2634209, 2798049,
    2802241, 3719794, 5931599, 2803276, 737906, 201188, 268772, 2789858, 664041, 3966182, 1788101,
    903365, 3573286, 741605, 1888485, 732517, 885957, 361861, 662757, 728293, 902498, 2822667,
    4915787, 2634305, 3376448, 728389, 722247, 728391]
/-- Ordered certificate data `quadCut6r2x1_cuts_t4` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t4 : List Nat :=
  [692551, 3975429, 98828, 3998188, 3804452, 2973060, 4864517, 3605004, 564644, 1613348]
/-- Ordered certificate data `quadCut6r2x1_cuts_t5` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t5 : List Nat := [665060,4795879,701856,5309894]
/-- Ordered certificate data `quadCut6r2x1_cuts_t6` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t6 : List Nat :=
  [793189, 1382465, 1250883, 1345120, 2431265, 2861473, 788064, 4981346, 3539042, 3942914, 797282,
    4758980, 230564, 492708, 2940165, 2399589, 728421, 2196608, 230528, 2329728, 2825376, 656548,
    1711268, 2329952, 728416, 2329956, 302436, 298507, 2399396, 2598052, 2916613, 2762916, 328866,
    3972357, 721157, 298340, 2329960, 4758982, 5473734, 3710500, 3710502, 3711526, 3710510,
    1852974, 235972, 3414374, 844334, 1852868]
/-- Ordered certificate data `quadCut6r2x1_cuts_t7` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t7 : List Nat :=
  [1415753, 793164, 3949132, 1588817, 3949137, 3949124, 3839041, 2897476, 168513, 201281, 2890304,
    726602, 2897380, 2733550, 2569796, 2898500, 6030927, 3952175, 669166, 4030627, 1719523,
    834787, 741605, 1956069, 664935, 819427, 295463, 3670403, 665829, 731365, 3473698, 655653,
    665893, 665895, 839008, 2759083, 4851179, 2569700]
/-- Ordered certificate data `quadCut6r2x1_cuts_t8` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t8 : List Nat :=
  [2755714, 1949824, 737408, 1888320, 910400, 891136, 724096, 200256, 3640804, 824384, 889920,
    1348138, 763439, 3915311, 1588817, 2866769, 3915299, 2959557, 2869795, 370214, 371238,
    2860583, 829993, 2869635, 3748268, 2704931, 2868771, 5999148, 3912268, 903596, 888130, 890178,
    890176, 3312965, 733447, 5081480, 2704771, 2991560]
/-- Ordered certificate data `quadCut6r2x1_cuts_t9` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t9 : List Nat :=
  [264290, 526434, 2365698, 827650, 2906466, 886882, 1941602, 2924770, 2162915, 2359523, 264419,
    2359555, 2359559, 827655, 268547, 197224, 2365538, 3676258, 2821474, 763394, 1348805, 1247751,
    1386020, 2397510, 2889158, 756231, 4951557, 2722980, 759301, 3905125, 4661667, 3875170,
    3408232, 196867, 822626, 2987106, 166050, 3612225, 3448065, 5507489, 4661665, 3613261, 303523,
    3613249, 3613251, 1817165, 1816995, 776781]
/-- Ordered certificate data `quadCut6r2x1_cuts_t10` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t10 : List Nat := [891267,4624768,4261281,870855]
/-- Ordered certificate data `quadCut6r2x1_cuts_t11` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t11 : List Nat :=
  [3872098, 98927, 863520, 4030787, 2905571, 2788844, 5097058, 3706479, 467395, 1516099]
/-- Ordered certificate data `quadCut6r2x1_cuts_t12` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t12 : List Nat :=
  [2820128, 1881153, 668737, 3738177, 1955904, 910400, 823554, 657473, 133602, 827456, 892992,
    1415561, 1652204, 2968044, 863820, 2968140, 4016518, 3906787, 2964870, 2735494, 2968966,
    2965030, 2603568, 6098476, 2964015, 835120, 302467, 370051, 2960773, 892298, 669957, 5017128,
    2735654, 2928232, 821536, 827680, 827682, 3410215]
/-- Ordered certificate data `quadCut6r2x1_cuts_t13` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t13 : List Nat := [823846,4725282,769637,4293124]
/-- Ordered certificate data `quadCut6r2x1_cuts_t14` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t14 : List Nat :=
  [167104, 429248, 2265344, 890112, 2806112, 2987168, 822464, 1873088, 2196677, 2262213, 167109,
    2262277, 890117, 2262278, 168198, 132552, 2265280, 3576000, 2754912, 863648, 4593158, 1417443,
    1416577, 1183141, 2466083, 855461, 2794083, 5048743, 2656481, 860583, 4006343, 1913350,
    1913359, 872975, 3544548, 3544550, 5410308, 4593156, 2496015, 3806560, 3310952, 132358,
    887136, 2924736, 265440, 3549668, 3516676, 366086]
/-- Ordered certificate data `quadCut6r2x1_cuts_t15` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t15 : List Nat :=
  [3809632, 67150, 763202, 1447398, 398950, 3966246, 5033408, 2905670, 2722382, 2886225]
/-- Ordered certificate data `quadCut6r2x1_cuts_t16` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t16 : List Nat :=
  [2985322, 2462148, 1348068, 4896129, 775657, 5865984, 3771904, 760995, 4009509, 4009516,
    2956680, 3312800, 626053, 1507936, 4361824, 1511008, 1513056, 2264677, 754279, 757351,
    1248677, 979367, 3051008, 100866, 3047943, 2725388, 2264684, 3051117, 2392688, 2004592,
    5901698, 3062176, 3608064, 3062272, 3804674, 2723333, 4869644, 5164556, 3062285, 2430080,
    2823296, 888197, 2263556, 3479139, 2755973, 1606151, 2873959, 3870306, 1802631, 2854279,
    5865996, 953600, 3047948, 3771552, 4817280, 5868928, 2493865, 2462157, 2502093, 2953672,
    265641, 2498985, 399648, 658825]
/-- Ordered certificate data `quadCut6r2x1_cuts_t17` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t17 : List Nat :=
  [3846337, 888070, 1409474, 925026, 6046241, 934434, 2793953, 1315364, 233924, 3853799, 3842537,
    3677249, 3841377, 692715, 695874, 4021637, 864640, 369061, 5053832, 765349, 3908005, 4564229,
    2958597, 4007072, 5055744, 4007296, 2958725, 4007304, 1415616, 3057166, 3682928, 2732656,
    2803200, 3548784, 3447245, 2392589, 3447405, 6206064, 959943, 3441152, 950784, 402958,
    4495776, 1350080, 2663936, 963086, 2195968, 298496, 963182, 2956544]
/-- Ordered certificate data `quadCut6r2x1_cuts_t18` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t18 : List Nat :=
  [3954146, 233922, 708071, 4891115, 790978, 3939778, 5443938, 2791778, 2791650, 4888935, 2791906,
    3840487, 3840491, 2968769, 655713, 1183141, 925957, 933445, 6012486, 2956678, 1416771,
    4010368, 4005258, 369059, 2597061, 4006150, 863624, 860709, 1348007, 1350055, 5544391,
    2398669, 970253, 2562663, 629357, 3054189, 970349, 2297454, 2732656, 6213232, 197223, 2196071,
    3346023, 953959, 2964071, 2735728, 956832, 3447310, 2726512, 2793831]
/-- Ordered certificate data `quadCut6r2x1_cuts_t19` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t19 : List Nat :=
  [3539559, 5639783, 794754, 3838530, 3838543, 2793963, 3801384, 1415555, 2462115, 5065190,
    876938, 2490594, 2490978, 5636583, 4591079, 5639791, 5091951, 2501231, 1511008, 3051104,
    2982370, 786944, 790016, 2941440, 3047950, 2425359, 33381, 2009712, 393698, 3048039, 3051119,
    5157487, 950631, 3703399, 3065447, 3065287, 2426467, 2884064, 1838560, 6128101, 4031077,
    3479044, 3965445, 655842, 2425346, 3478755, 3975395, 3346032, 2425058, 1606151, 1609223,
    1343938, 3065454, 979392, 4522503, 1616391, 885226, 2727370, 229834, 2720202, 632135, 2462157,
    3772877, 2796971]
/-- Ordered certificate data `quadCut6r2x1_cuts_t20` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t20 : List Nat :=
  [2918761, 1415745, 2398817, 4997668, 877130, 5801378, 3705250, 862438, 3908999, 2860588,
    2861608, 2558474, 2398832, 2565744, 2857576, 166410, 2561546, 463170, 723498, 559655, 3027458,
    1182215, 3410146, 1443266, 4458946, 1444290, 1450434, 853445, 854469, 2361799, 3869088,
    3541410, 3017122, 3027362, 2656679, 4076045, 5966368, 4933165, 5129773, 100768, 3016101,
    2459085, 1974733, 979461, 3017230, 3711533, 3410478, 3415105, 3809345, 2362785, 3415494,
    821799, 919810, 5801517, 4064813, 4752930, 5802530, 3705058, 1672613, 2970053, 2820647,
    3803584, 1902117, 2951717]
/-- Ordered certificate data `quadCut6r2x1_cuts_t21` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t21 : List Nat :=
  [3954240, 804421, 334432, 4986443, 694880, 4395360, 2888032, 3844704, 2887840, 4985189, 2888256,
    3936837, 3936843, 3916931, 722276, 1247751, 955655, 6113763, 969191, 1385958, 2861603, 300550,
    3914274, 3910185, 3740899, 3904771, 759175, 763432, 2889061, 2494917, 2669005, 6178253,
    1413637, 1415685, 935437, 561678, 3019278, 935438, 5608037, 2230894, 2462320, 132549, 2164165,
    3279301, 920005, 2658765, 922114, 2462317, 2863557, 2704845]
/-- Ordered certificate data `quadCut6r2x1_cuts_t22` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t22 : List Nat :=
  [2898051, 821507, 1345120, 960864, 963968, 5944708, 1250689, 2889284, 3950149, 3937866, 334433,
    2533504, 3942756, 797152, 793163, 4021799, 300551, 768546, 4958760, 861703, 5612807, 2862343,
    4003335, 3910882, 4959490, 3911202, 2862631, 3911208, 2861314, 3618253, 2669005, 1348194,
    3026541, 2903458, 3616205, 6175181, 2459149, 2462222, 929381, 3510896, 3507618, 918946,
    2731426, 4559362, 1413730, 470637, 932461, 932462, 2164130, 362914]
/-- Ordered certificate data `quadCut6r2x1_cuts_t23` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_t23 : List Nat :=
  [3605957, 5704133, 693280, 3938784, 2890319, 2889291, 3867976, 2398726, 1348134, 4963907,
    775721, 820809, 2665065, 568613, 329321, 2655849, 2893323, 2398832, 3709552, 2557088, 2557376,
    5703237, 4655685, 5704270, 5028430, 460352, 918885, 3034725, 3769797, 3016133, 3034565,
    4065870, 5126734, 3612238, 1444290, 3017154, 689570, 690594, 3003810, 33223, 1973709, 2917952,
    3376717, 3016301, 2786882, 1739330, 3966407, 6063687, 2327968, 722496, 3415457, 4031911,
    2326982, 1410656, 4083310, 3279309, 979554, 2327712, 4425125, 1672613, 1673637, 1678757,
    2366661, 2989253]

private theorem ok_t0 : validCell 20 30 moves L2 L3 1 0 quadCut6r2x1_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 20 30 moves L2 L3 1 1 quadCut6r2x1_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 20 30 moves L2 L3 1 2 quadCut6r2x1_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 20 30 moves L2 L3 1 3 quadCut6r2x1_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 20 30 moves L2 L3 1 4 quadCut6r2x1_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 20 30 moves L2 L3 1 5 quadCut6r2x1_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 20 30 moves L2 L3 1 6 quadCut6r2x1_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 20 30 moves L2 L3 1 7 quadCut6r2x1_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 20 30 moves L2 L3 1 8 quadCut6r2x1_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 20 30 moves L2 L3 1 9 quadCut6r2x1_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 20 30 moves L2 L3 1 10 quadCut6r2x1_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 20 30 moves L2 L3 1 11 quadCut6r2x1_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 20 30 moves L2 L3 1 12 quadCut6r2x1_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 20 30 moves L2 L3 1 13 quadCut6r2x1_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 20 30 moves L2 L3 1 14 quadCut6r2x1_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 20 30 moves L2 L3 1 15 quadCut6r2x1_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 20 30 moves L2 L3 1 16 quadCut6r2x1_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 20 30 moves L2 L3 1 17 quadCut6r2x1_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 20 30 moves L2 L3 1 18 quadCut6r2x1_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 20 30 moves L2 L3 1 19 quadCut6r2x1_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 20 30 moves L2 L3 1 20 quadCut6r2x1_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 20 30 moves L2 L3 1 21 quadCut6r2x1_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 20 30 moves L2 L3 1 22 quadCut6r2x1_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 20 30 moves L2 L3 1 23 quadCut6r2x1_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r2x1_cuts_r2_x1` for the quad cut6r2x1 case. -/
noncomputable def quadCut6r2x1_cuts_r2_x1 : List (List Nat) :=
  [quadCut6r2x1_cuts_t0, quadCut6r2x1_cuts_t1, quadCut6r2x1_cuts_t2, quadCut6r2x1_cuts_t3,
    quadCut6r2x1_cuts_t4, quadCut6r2x1_cuts_t5, quadCut6r2x1_cuts_t6, quadCut6r2x1_cuts_t7,
    quadCut6r2x1_cuts_t8, quadCut6r2x1_cuts_t9,
    quadCut6r2x1_cuts_t10, quadCut6r2x1_cuts_t11, quadCut6r2x1_cuts_t12, quadCut6r2x1_cuts_t13,
      quadCut6r2x1_cuts_t14, quadCut6r2x1_cuts_t15, quadCut6r2x1_cuts_t16, quadCut6r2x1_cuts_t17,
      quadCut6r2x1_cuts_t18,
    quadCut6r2x1_cuts_t19, quadCut6r2x1_cuts_t20, quadCut6r2x1_cuts_t21, quadCut6r2x1_cuts_t22,
      quadCut6r2x1_cuts_t23]

theorem cut_r2_x1 : validRepRound 20 30 moves L2 L3 1 quadCut6r2x1_cuts_r2_x1 = true := by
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

end Sun273568.Quad.Prune6
