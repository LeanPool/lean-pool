/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x4 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x4_cuts_t0` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t0 : List Nat :=
  [2999557, 872929, 4005153, 6154593, 4005281, 4038049, 4057505, 2956713, 4057515, 5067243,
    3009005, 4038059, 2956779, 5086501, 2690409, 3008869, 2956777, 5086699, 2989549, 3650917,
    2962789, 900453, 1915233, 2956781, 432481, 2964833, 198950, 198982, 661830, 198985, 694601,
    3971490, 301481, 3709122, 3643686, 1885410, 708036, 640261, 904453, 1953192, 903589, 866665,
    6147557, 601450, 1912170, 688451, 2785840, 920001, 2793006, 6135269, 495973, 233633, 3379749,
    2327077, 4035051]
/-- Ordered certificate data `quadCut3r1x4_cuts_t1` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t1 : List Nat :=
  [1918505, 2969132, 2966057, 892129, 859431, 5086625, 892327, 5086701, 1925345, 5103841, 3008737,
    3008801, 4057383, 2989481, 877025, 4055521, 3008993, 4057575, 2956777, 2989545, 3009001,
    798177, 896481, 893351, 2394663, 887335, 893479, 891109, 4040167, 885031, 859361, 4005153,
    4037921, 861735, 911911, 629194, 1756618, 3447210, 2791881, 825766, 570598, 433677, 892429,
    898573, 640386, 6080002, 5053997, 4719015, 956710, 2919588, 1871044, 1871045, 822821, 1284546,
    826530, 761381, 3378725, 1936933, 1957413, 875745, 762081]
/-- Ordered certificate data `quadCut3r1x4_cuts_t2` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t2 : List Nat :=
  [3749191, 2753895, 787815, 2896231, 607779, 903587, 871881, 903594, 2527715, 871918, 598567,
    594147, 2852896, 639136, 1718631, 539142, 672262, 690529, 2623846, 2865184, 1509408, 266723,
    2930151, 559562]
/-- Ordered certificate data `quadCut3r1x4_cuts_t3` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t3 : List Nat :=
  [3008904, 3884193, 3067174, 2954726, 6198759, 6216167, 3067369, 2722345, 1781057, 3511649,
    3872097, 4926817, 732522, 2823659, 4053313, 3773999, 3882337, 1903083, 1782251, 1923563,
    724321, 429603, 2968969, 526889, 2528451, 4017542, 902472, 568746, 568737, 5966144, 570789,
    5846437, 1656229, 902568, 1414465, 1938753, 32997, 1479905, 858504, 891272, 823557, 823749,
    2920904, 775554, 963744, 979392, 363043, 370786, 976035, 974306, 562401]
/-- Ordered certificate data `quadCut3r1x4_cuts_t4` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t4 : List Nat :=
  [1944097, 895526, 469542, 536673, 959777, 894497, 627909, 371073, 1616132, 2825543, 2670920,
    3710472, 3710474, 3479810, 3578114, 436482, 4921607, 530760, 2660680, 3873096, 2835784,
    2663786, 2827722, 497890, 2005218, 965858, 134504, 2599170, 6141442, 201195, 2697346, 2950564,
    1486316]
/-- Ordered certificate data `quadCut3r1x4_cuts_t5` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t5 : List Nat :=
  [2365831, 268711, 197159, 301607, 1850789, 727466, 2330115, 702917]
/-- Ordered certificate data `quadCut3r1x4_cuts_t6` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t6 : List Nat :=
  [3935787, 4690180, 2658691, 496104, 561667, 689282, 688610, 561676, 906756, 1245314, 3833986,
    1742978]
/-- Ordered certificate data `quadCut3r1x4_cuts_t7` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t7 : List Nat :=
  [2723142, 2002246, 2903430, 2804929, 5934275, 3837251, 3837254, 2805062, 2804833, 465446,
    965828, 1546534, 965988, 1546598, 2014566, 2728263, 691651, 691654, 467169, 2865605, 2920840,
    694370, 692418, 2496868, 3069323, 3051908]
/-- Ordered certificate data `quadCut3r1x4_cuts_t8` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t8 : List Nat :=
  [2918694, 3982533, 3719685, 5031429, 1809892, 3782917, 889157, 2462024, 4624712, 437576,
    2462120, 3510698, 2231557, 2527557, 134469, 888133, 4328776, 1477960, 2986405, 6001064,
    631234, 839111, 303560, 2728392, 2936269, 2396417, 496033, 638509, 1678818, 2770432, 971040,
    2490915, 4424227, 950763, 433696, 3683872, 393771, 2535968, 537120, 1279534, 5152238, 539141,
    465416, 573829, 624174, 919088, 3379363, 1970689, 921632, 5476448, 1970273, 3674273, 234016,
    234019, 234021, 725541, 1671713, 4428035, 964864, 2527749, 3683845, 1483841, 332132, 626819,
    3781796]
/-- Ordered certificate data `quadCut3r1x4_cuts_t9` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t9 : List Nat :=
  [4830504, 1380768, 1413536, 371104, 5875113, 2462120, 501030, 708008, 2794921, 634280, 302505,
    633254, 725222, 1677606, 740873, 3773864, 633094, 3778984, 430504, 430505, 4034822, 2989318,
    5575078, 1946885, 661798, 971046]
/-- Ordered certificate data `quadCut3r1x4_cuts_t10` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t10 : List Nat :=
  [2805061, 627077, 692613, 2805125, 2805130, 3781154, 2805285, 3779111, 708138, 3853868, 133477,
    706949, 2501159, 332335, 2691629, 725549, 2490919, 602663, 596394, 1689994, 706988, 708012,
    969127, 636398, 332865, 3772908, 708010, 1622533, 708008, 692648, 134405, 3805544, 904610,
    2969000, 6164907, 939435, 921953, 873896, 3773696, 4827552, 1987937, 655655, 2916679, 920065,
    329920, 333216, 5871008, 1216936, 2725288, 3784237, 1545632, 4832672, 632360, 633376, 2490915,
    3680581, 5937508, 698693, 4900229, 559268, 2500933, 2670981, 939531, 2753063, 668199, 655913,
    807463, 2753830]
/-- Ordered certificate data `quadCut3r1x4_cuts_t11` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t11 : List Nat :=
  [2805288, 5869896, 4821418, 3772810, 3772970, 726573, 2789922, 3871082, 692776, 2955649, 860705,
    694828, 891271, 2331048, 630184, 1771882, 3778024, 632301, 3445224, 299501, 4821485, 1741227,
    2986411, 5100971, 302536, 1937834, 3001770, 2396416, 4934976, 4821408, 692648, 2805160,
    640426, 2729449, 1953257, 2986180, 1933572, 2986244, 1937670, 889188, 909670, 3001764, 299492,
    3001828, 3886528, 3777992, 2986404, 1671428, 4821252, 5869988, 3001604, 399586, 793824,
    973922, 727425, 2953608, 2870691, 2331045, 970275, 630181, 1678433, 2727073, 3772512, 3772576,
    1282145, 626785, 740512, 732421, 1413413, 922113, 1781032, 692515, 929029]
/-- Ordered certificate data `quadCut3r1x4_cuts_t12` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t12 : List Nat :=
  [969923, 806435, 804394, 902698, 4055594, 895301, 1880384, 1948197, 2858401, 629792, 3545152,
    569408, 399872, 2497026, 6197768, 2928968, 2627680, 1579040, 199777, 2922592, 3981408, 395777,
    537130, 3683424, 2924007, 2001413, 754848, 755874, 756226, 756229, 4049317, 896357, 2701475,
    4798821, 1653155, 4012451, 1919395, 1653157, 1948069, 2689379, 1511845, 5604512]
/-- Ordered certificate data `quadCut3r1x4_cuts_t13` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t13 : List Nat :=
  [897570, 964045, 603597, 2008525, 627142, 5935561, 707780, 904518, 903497, 2426278, 888360,
    760362, 2868553]
/-- Ordered certificate data `quadCut3r1x4_cuts_t14` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t14 : List Nat :=
  [534593, 2992193, 1925670, 707781, 3212779, 395755, 799211, 603562, 2929991, 837959, 787812,
    799204, 656875, 931142, 877896, 1892679, 2164068, 558244, 2656612, 2665963, 771562]
/-- Ordered certificate data `quadCut3r1x4_cuts_t15` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t15 : List Nat :=
  [957635, 791748, 2496806, 791878, 166051, 493731, 496803, 497957, 956774, 595365, 596389,
    4022763, 2890084, 596388, 792772, 431653, 167459, 472455, 433613, 692685, 823559, 841991,
    496073, 506313, 706980, 804992, 2689152, 1837184, 1607808, 560257, 738625]
/-- Ordered certificate data `quadCut3r1x4_cuts_t16` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t16 : List Nat :=
  [371075, 559458, 2629125, 3644943, 428388, 538120, 2596325, 841890, 572738, 1283329, 525763,
    770501, 1580485, 1115395, 525571, 1836291, 2900227, 1836483, 2900419, 1574344, 1836488,
    1851848, 2624008, 2997738, 703815, 4727237, 499176, 4032834, 2801130, 4921898, 736741,
    1513998, 1514030, 4659760, 917921, 3021226, 3750210, 3029314, 465322, 2566594, 932290,
    1948106, 932298, 1513933, 899598, 2562605, 1248800, 462381, 2022789, 759236, 3908037, 2965956]
/-- Ordered certificate data `quadCut3r1x4_cuts_t17` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t17 : List Nat :=
  [826882, 761349, 4622852, 2864644, 1816075, 2897422, 740608, 4935168, 6216200, 2723328, 2821632,
    630912, 638116, 1519008, 4659661, 428384, 2820448, 1487403, 4983300, 3945988, 4102308, 952708,
    3956228, 438820, 759972, 3574148, 1815940, 974213, 1859012, 1859086, 1858788, 765380, 765385,
    797198, 695780]
/-- Ordered certificate data `quadCut3r1x4_cuts_t18` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t18 : List Nat := [858561,3513474,558338,197161]
/-- Ordered certificate data `quadCut3r1x4_cuts_t19` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t19 : List Nat :=
  [700962, 3605923, 3936608, 624928, 2885984, 728521, 2820448, 624992, 3606987, 932096]
/-- Ordered certificate data `quadCut3r1x4_cuts_t20` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t20 : List Nat :=
  [669062, 429542, 3811718, 1350113, 2824673, 3884513, 1284193, 734625, 491882, 639301, 1579429,
    1889506, 3972194, 3987682, 5015970, 2328994, 841826, 636360, 657824, 2954496, 974083, 303560,
    2263296, 4000000, 4563203, 2954568, 369091, 434728, 533038, 821664, 434628, 5772545, 628256,
    431656, 857440, 857448, 267816, 533032, 538152, 863491, 533040, 625101, 231680, 1907968,
    433600, 234752, 536072, 3346888, 3346920, 2298350, 790823, 395361, 1446241, 3543553, 2298382,
    790983, 1937895, 2493537, 569827, 831971, 569835, 395779, 492673, 3967362, 1544455, 827820,
    2764104, 2633032]
/-- Ordered certificate data `quadCut3r1x4_cuts_t21` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t21 : List Nat :=
  [895366, 905670, 561698, 2400743, 2396676, 625924, 1805376, 1806529, 625920, 3028384, 832928,
    3571840, 976426, 2265345, 758816, 1811520, 2265601, 604610, 3516865, 774602, 890282, 891306]
/-- Ordered certificate data `quadCut3r1x4_cuts_t22` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t22 : List Nat :=
  [300417, 2992321, 2498887, 670055, 300097, 2695495, 1651015, 468096, 826793, 2923938, 1875437,
    6004130, 2940322, 269731, 827811, 1318371, 3415533, 841826, 671872, 3886208, 528513, 2839840,
    1739044, 5985572, 528836, 2855364, 3916228, 3883524, 430535, 2788481, 1742145, 3839105,
    1216833, 672036, 3675460, 534020, 4929792, 232898, 1514952, 539150, 464384, 836036, 1578500,
    833984, 2961952, 2858405, 2961536, 2961632, 4010212, 870596, 596198, 2332967, 760137, 858662,
    2857513, 760362, 876079, 2955818, 3807561, 853478]
/-- Ordered certificate data `quadCut3r1x4_cuts_t23` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_t23 : List Nat :=
  [2837991, 2800965, 1968554, 2969128, 2800960, 2965828, 899528, 468424, 632264, 868906, 932290,
    3062210, 3539009, 925185]

private theorem ok_t0 : validCell 18 30 moves L1 L2 4 0 quadCut3r1x4_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 4 1 quadCut3r1x4_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 4 2 quadCut3r1x4_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 4 3 quadCut3r1x4_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 4 4 quadCut3r1x4_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 4 5 quadCut3r1x4_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 4 6 quadCut3r1x4_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 4 7 quadCut3r1x4_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 4 8 quadCut3r1x4_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 4 9 quadCut3r1x4_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 4 10 quadCut3r1x4_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 4 11 quadCut3r1x4_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 4 12 quadCut3r1x4_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 4 13 quadCut3r1x4_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 4 14 quadCut3r1x4_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 4 15 quadCut3r1x4_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 4 16 quadCut3r1x4_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 4 17 quadCut3r1x4_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 4 18 quadCut3r1x4_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 4 19 quadCut3r1x4_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 4 20 quadCut3r1x4_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 4 21 quadCut3r1x4_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 4 22 quadCut3r1x4_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 4 23 quadCut3r1x4_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x4_cuts_r1_x4` for the quad cut3r1x4 case. -/
noncomputable def quadCut3r1x4_cuts_r1_x4 : List (List Nat) :=
  [quadCut3r1x4_cuts_t0, quadCut3r1x4_cuts_t1, quadCut3r1x4_cuts_t2, quadCut3r1x4_cuts_t3,
    quadCut3r1x4_cuts_t4, quadCut3r1x4_cuts_t5, quadCut3r1x4_cuts_t6, quadCut3r1x4_cuts_t7,
    quadCut3r1x4_cuts_t8, quadCut3r1x4_cuts_t9,
    quadCut3r1x4_cuts_t10, quadCut3r1x4_cuts_t11, quadCut3r1x4_cuts_t12, quadCut3r1x4_cuts_t13,
      quadCut3r1x4_cuts_t14, quadCut3r1x4_cuts_t15, quadCut3r1x4_cuts_t16, quadCut3r1x4_cuts_t17,
      quadCut3r1x4_cuts_t18,
    quadCut3r1x4_cuts_t19, quadCut3r1x4_cuts_t20, quadCut3r1x4_cuts_t21, quadCut3r1x4_cuts_t22,
      quadCut3r1x4_cuts_t23]

theorem cut_r1_x4 : validRepRound 18 30 moves L1 L2 4 quadCut3r1x4_cuts_r1_x4 = true := by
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
