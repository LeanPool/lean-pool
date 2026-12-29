/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x2 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x2_cuts_t0` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t0 : List Nat :=
  [657571, 2230435, 2756771, 6072580, 2838824, 296133, 2860485, 1484230, 3712454, 3716550,
    1484235, 632302, 763340, 532974, 762213, 2524614, 689312, 2859467, 2832677, 2832709, 2734565,
    2838787, 741704, 2838979, 2838984, 494051, 1709219, 3342880, 860715, 2365899, 5815714,
    2590114, 2655650, 1541613, 4079012, 572962, 3718701, 801923, 1890756, 2836611, 605667, 841892,
    493028, 492964, 1822785, 867558]
/-- Ordered certificate data `quadCut3r1x2_cuts_t1` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t1 : List Nat :=
  [4787590, 2985354, 562472, 1781185, 332163, 3803526, 264646, 5900742, 2755020, 3868867, 723395,
    5069251, 723398]
/-- Ordered certificate data `quadCut3r1x2_cuts_t2` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t2 : List Nat :=
  [2769220, 3985732, 539976, 4326729, 501064, 2625865, 165318, 2393546, 528710, 5965248, 787585,
    2884897, 2884900, 805156, 2941153, 33097, 786761, 2904545, 1958183, 4325703, 839841, 3946754,
    2261448, 434670, 1846535, 4751810, 805124, 792839, 903460, 909604, 591144, 1836328, 805160,
    886121, 823716, 1508512, 559587, 559617, 1607777, 3967457, 2670115, 4753889, 3812711, 3985889,
    805352, 3735809, 1704097, 1855905, 196866, 2889986, 2890146, 2890152, 6050216, 2897153,
    432552, 2766248, 4994472, 1847361, 799138, 2130272, 2361828]
/-- Ordered certificate data `quadCut3r1x2_cuts_t3` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t3 : List Nat :=
  [464330, 5104103, 2528714, 701898, 3581382, 267722, 2564554, 3618250, 2837998, 2820654, 2528778,
    2261518, 2523662, 4625934, 2523590, 2523654, 5904806, 5675521, 819592, 638446, 3882080,
    3882081, 4935777, 2590150, 492993, 656833, 1719745, 2753987, 2589926, 723491, 723395, 1903139,
    854564]
/-- Ordered certificate data `quadCut3r1x2_cuts_t4` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t4 : List Nat :=
  [2862337, 2852129, 5014819, 843048, 761095, 3681537, 1815815, 2900513, 2852097, 820483, 3983715,
    4120040, 2858440, 2006472, 2022856, 3917257, 2006504, 1613294, 2006510, 2022894, 1344965,
    1757538, 674153, 3813769, 905576, 667910, 635270, 668038, 1723782, 3813768, 2757003, 3539368,
    1946027, 5910786, 1651048, 3813762, 3846571, 591203, 2917473, 1992035, 594347, 3753387,
    598080, 627116]
/-- Ordered certificate data `quadCut3r1x2_cuts_t5` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t5 : List Nat :=
  [2858211, 906656, 859660, 1938464, 361735, 3900679, 942632, 926116, 404641, 934308, 531585,
    2662825, 267780, 926212, 892384, 2261377, 2556385, 2556387, 1981632, 539107, 536043, 4096260,
    3076490, 360940, 1950187, 885096, 2457960]
/-- Ordered certificate data `quadCut3r1x2_cuts_t6` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t6 : List Nat :=
  [1549608, 1975592, 1991976, 2917825, 2926024, 1975752, 1992136, 1975753, 3040713, 2932200,
    843246, 3912096, 755136, 2832897, 4949472, 2917857, 3610049, 2921921, 1887685, 828869,
    2968042, 864749, 1279239, 1960354, 873933, 603460, 1914180, 870724, 2959786, 870852, 2968010,
    1755563, 2690507, 4016450, 6113730, 1651149, 3000747, 2601387, 403883, 394656, 2022816,
    3900448, 436586, 399458]
/-- Ordered certificate data `quadCut3r1x2_cuts_t7` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t7 : List Nat :=
  [165317, 3966405, 973326, 1748065, 906595, 2925728, 665130, 2460993, 2624801, 2624800, 2016387,
    538912, 464297, 4125066, 4066758, 167241, 1751465, 691661, 3313101, 956774, 595169, 964966,
    468161, 3643883, 367142, 956966, 697635]
/-- Ordered certificate data `quadCut3r1x2_cuts_t8` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t8 : List Nat :=
  [5512385, 1852705, 573889, 573897, 499078, 3915238, 2871782, 607649, 5163403, 3651942, 2603467,
    2999786, 2994657, 776553, 4021734, 768358, 768422, 768427, 735593, 3815846, 2906569, 657702,
    768390, 800201, 2871493, 774629, 807337, 2767273, 1574050, 599424, 834691, 5735555, 401505,
    2994497, 401731, 269635, 1650753, 1781825, 2994241, 4048961, 2994658, 2535906, 2995682,
    1651073]
/-- Ordered certificate data `quadCut3r1x2_cuts_t9` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t9 : List Nat :=
  [368801, 2465985, 368837, 401953, 404001, 2464961, 3380586, 168330, 4428170, 234890, 2332043,
    2364811, 332332, 1384876, 2495883, 2364843, 2626987, 5576106, 267692, 269670, 3946957,
    2900429, 465350, 2628038, 166081, 198849, 201921, 529830, 2898342, 727489, 5980522, 890179,
    1938851, 890282, 2626922, 1450379, 2626986, 2632106, 858306, 2960614, 432390, 267753, 4964645,
    1379492, 1926663, 527904, 2621984, 633257, 532770, 3675429, 872737, 656705, 726339, 726340,
    1348932, 3004739, 2989379, 2366561, 3881283, 5701696, 368064, 661953, 465345, 367047, 464065,
    464353, 268737, 2955723, 198181, 800236, 2864622, 236078, 1937955, 65762, 100677, 100741]
/-- Ordered certificate data `quadCut3r1x2_cuts_t10` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t10 : List Nat :=
  [4014436, 3719588, 835908, 835940, 836004, 836011, 2965995, 2906600, 874987, 2975012, 2974948,
    877863, 3982628, 2671016, 854500, 740840, 803309, 844269, 3985700, 2801033, 2804001, 5124522,
    504161, 1785313, 4495489, 506113, 506344, 566596, 1508578, 400707, 771264, 5801152, 1651009,
    1650753, 3846209, 2803777, 2804002, 2738466, 2805026, 596000, 596352, 2804097, 1853505,
    301440]
/-- Ordered certificate data `quadCut3r1x2_cuts_t11` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t11 : List Nat :=
  [3608971, 6044076, 4559243, 3616139, 2464170, 1644970, 2698666, 3616171, 2567596, 1748320,
    699776, 699787, 264321, 794881, 532740, 2834788, 362625, 368769, 2564356, 470372, 2832744,
    2834792, 370058, 301476, 2467242, 3515820, 3512747, 1249642, 366954, 5580170, 371082, 596481,
    2397313, 201953, 332298, 2299009, 201956, 594433, 5028327, 465378, 3616231, 367081, 430571,
    1823269, 459267, 2559491, 1179878, 631236, 2757796, 663682, 300291, 860417, 532737, 267525,
    535681, 535841, 268545, 3809704, 263687, 2936104, 740681, 303624, 872929, 853377, 798080,
    798086, 1416582, 2905472, 2794880, 2398240, 3948928, 5770338, 65863, 65927, 1747456, 100514]
/-- Ordered certificate data `quadCut3r1x2_cuts_t12` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t12 : List Nat :=
  [2327944, 6030595, 469380, 4021638, 2963846, 564684, 571852, 4523500, 361732, 3615212, 4689154,
    1775045, 3883458, 2461128, 629032, 875745, 2873505, 99820, 4525445, 2971937, 1791461, 724460,
    2819553, 733670, 722113, 2819558, 729541, 733638, 700902, 742886, 689645, 394734, 1770990,
    733678, 1574115, 493856, 2670080, 3901729, 1542176, 4688161, 494113, 764262, 3542465, 4003237,
    4021537, 733641, 1903841, 2196899, 2296102, 1923425, 1787969, 739682, 2826594, 2837953,
    265666, 2826690, 631243, 3875275, 4935115, 4017611, 5069259]
/-- Ordered certificate data `quadCut3r1x2_cuts_t13` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t13 : List Nat :=
  [570664, 3775748, 3779976, 904584, 2723364, 4828712, 2731564, 2461224, 2723368, 6103396, 757194,
    5874209, 2723076, 2886152, 2897192, 5985573, 366984, 2627976, 535944, 2736520, 2901024,
    6119456, 2901088, 2655492, 2950400, 558337, 853249, 1918209, 2655396, 788992, 788736, 1706496,
    657926]
/-- Ordered certificate data `quadCut3r1x2_cuts_t14` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t14 : List Nat :=
  [2974190, 6001094, 2959584, 2427104, 854240, 885987, 3971496, 230628, 3644676, 1678596, 3783940,
    2923783, 826696, 2721028, 465192, 825767, 1678760, 433448, 2635047, 2900359, 2900455, 2974144,
    877004, 2973952, 4022728, 559392, 1912032, 3411459, 662029, 2365864, 569632, 1858822, 2896064,
    4767074, 572930, 3718667, 810214, 4113766, 738496, 1607017, 2590050, 2655586, 558374, 558438,
    1926209, 672932]
/-- Ordered certificate data `quadCut3r1x2_cuts_t15` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t15 : List Nat :=
  [2785674, 4587844, 1840385, 503278, 6097156, 4000068, 4000072, 332096, 198916, 3934336, 788736,
    6050048, 788740]
/-- Ordered certificate data `quadCut3r1x2_cuts_t16` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t16 : List Nat :=
  [2957859, 2982311, 936288, 167429, 664097, 2687365, 2967977, 2916813, 2263402, 1921485, 3314024,
    2757060, 5900747, 1804747, 5902795, 1704397, 2229604, 2164073, 2164169, 1855908, 2163143,
    827777, 1481954, 969099, 772613, 928171, 590252]
/-- Ordered certificate data `quadCut3r1x2_cuts_t17` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t17 : List Nat :=
  [1876525, 4101249, 2024705, 6217988, 6005128, 908681, 3908008, 3908012, 3409287, 262407, 753927,
    755079, 896553, 2957538, 3411273, 2588704, 2264545, 729633, 267809, 530819]
/-- Ordered certificate data `quadCut3r1x2_cuts_t18` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t18 : List Nat :=
  [5637152, 5944876, 2000330, 975300, 954794, 4100586, 269536, 878115, 853453, 2966882, 1902947,
    2973219, 4753766, 2491618, 3780672, 400608, 629984, 5877984, 2720994, 2732258, 2732418,
    4829575, 2721314, 3769895, 2728320, 2870663, 3540032, 2720832, 230624, 2720992, 401792,
    1689991, 2721312, 3920257, 1836353, 1723777, 1683841, 2229569, 627009, 132418, 623938, 627010,
    1847680, 1443200, 1672576, 1443202, 5636128, 634912, 2492673, 3539202, 666092, 3774892]
/-- Ordered certificate data `quadCut3r1x2_cuts_t19` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t19 : List Nat :=
  [1841539, 975235, 2925957, 765224, 2592131, 2592291, 4990508, 2990435, 2854184, 437610, 3414434,
    267690, 889255, 369002, 3413416, 432452, 2589728, 2826337, 2819233, 2826401, 1777827, 1787043,
    500001, 2433381, 1785313, 2922987, 1784992, 1784993, 558629, 566627, 566819, 4767269, 500067,
    303465, 301483, 1549867, 2589857, 3840259, 809315, 2021731, 2023779, 1851779, 967043, 5169547,
    727299, 792672, 6111747, 494624, 539808, 2591905, 495072, 3673568, 1838560, 2592225, 3245568,
    3673600, 529923, 2264591, 2625039, 3873251, 741861, 2756072, 736741, 736736, 495104, 893285,
    622882, 928096, 939072, 928032, 928105, 797099, 977456, 868912]
/-- Ordered certificate data `quadCut3r1x2_cuts_t20` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t20 : List Nat :=
  [6147594, 5833825, 940294, 3025289, 928139, 1967496, 301219, 774656, 656744, 2768290, 1706400,
    2937344, 4688292, 1770881, 436609, 2426241, 1788227, 596291, 329090, 427394, 436610, 1652033,
    1914177, 4023617, 2688162, 2524322, 2700386, 2529603, 2929989, 2524258, 2688098, 296099,
    2524323, 435363, 2700610, 1487173, 2524674, 2524675, 3573253, 2700450, 599203, 4797603,
    4797765, 3580266, 856393, 1639747, 1639746, 1475907, 5835873, 603233, 2689473, 3739074]
/-- Ordered certificate data `quadCut3r1x2_cuts_t21` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t21 : List Nat :=
  [2791840, 2916846, 824814, 1777984, 4922890, 2654720, 2654528, 2858311, 940352, 366987, 3414370,
    698725, 628140, 3938336, 2655329, 1841376, 1850592, 2884833, 2889953, 2298279, 563681,
    1852705, 2859433, 1852641, 1852643, 493063, 499104, 499200, 5815815, 563616, 269739, 236013,
    1613325, 2655457, 809376, 1989024, 1991072, 4039104, 1784128, 932160, 5134762, 795072, 729184,
    5913120, 557153, 2654433, 571619, 2654497, 3604771, 557347, 1769763, 470560, 3179043, 3605027,
    2458153, 2556457, 3940640, 876839, 3998153, 804135, 804131, 557603, 202156, 2464203, 631174,
    954787, 978018, 725419, 954851, 954861, 694695, 429538, 938544, 670256]
/-- Ordered certificate data `quadCut3r1x2_cuts_t22` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t22 : List Nat :=
  [2759168, 2788709, 962979, 360999, 858625, 2493767, 2854248, 3813867, 1903976, 1870248, 6097320,
    2197765, 1923430, 2426278, 3212776, 3212781, 2959622, 1921384, 6105512, 2468301, 2460076,
    930218, 832039, 954795, 760129, 1680546, 396650]
/-- Ordered certificate data `quadCut3r1x2_cuts_t23` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_t23 : List Nat :=
  [1808907, 1990081, 4074689, 6183366, 2294252, 3705953, 2457889, 793089, 367105, 467264, 3971434,
    6068682, 2922955, 841194, 3343685, 820549, 200133, 822725, 693775, 2758818]

private theorem ok_t0 : validCell 18 30 moves L1 L2 2 0 quadCut3r1x2_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 2 1 quadCut3r1x2_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 2 2 quadCut3r1x2_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 2 3 quadCut3r1x2_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 2 4 quadCut3r1x2_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 2 5 quadCut3r1x2_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 2 6 quadCut3r1x2_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 2 7 quadCut3r1x2_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 2 8 quadCut3r1x2_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 2 9 quadCut3r1x2_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 2 10 quadCut3r1x2_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 2 11 quadCut3r1x2_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 2 12 quadCut3r1x2_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 2 13 quadCut3r1x2_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 2 14 quadCut3r1x2_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 2 15 quadCut3r1x2_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 2 16 quadCut3r1x2_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 2 17 quadCut3r1x2_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 2 18 quadCut3r1x2_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 2 19 quadCut3r1x2_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 2 20 quadCut3r1x2_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 2 21 quadCut3r1x2_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 2 22 quadCut3r1x2_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 2 23 quadCut3r1x2_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x2_cuts_r1_x2` for the quad cut3r1x2 case. -/
noncomputable def quadCut3r1x2_cuts_r1_x2 : List (List Nat) :=
  [quadCut3r1x2_cuts_t0, quadCut3r1x2_cuts_t1, quadCut3r1x2_cuts_t2, quadCut3r1x2_cuts_t3,
    quadCut3r1x2_cuts_t4, quadCut3r1x2_cuts_t5, quadCut3r1x2_cuts_t6, quadCut3r1x2_cuts_t7,
    quadCut3r1x2_cuts_t8, quadCut3r1x2_cuts_t9,
    quadCut3r1x2_cuts_t10, quadCut3r1x2_cuts_t11, quadCut3r1x2_cuts_t12, quadCut3r1x2_cuts_t13,
      quadCut3r1x2_cuts_t14, quadCut3r1x2_cuts_t15, quadCut3r1x2_cuts_t16, quadCut3r1x2_cuts_t17,
      quadCut3r1x2_cuts_t18,
    quadCut3r1x2_cuts_t19, quadCut3r1x2_cuts_t20, quadCut3r1x2_cuts_t21, quadCut3r1x2_cuts_t22,
      quadCut3r1x2_cuts_t23]

theorem cut_r1_x2 : validRepRound 18 30 moves L1 L2 2 quadCut3r1x2_cuts_r1_x2 = true := by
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
