/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x7 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x7_cuts_t0` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t0 : List Nat :=
  [4100554, 2702784, 1755584, 2795981, 5949901, 936397, 1741313, 835077, 1741312, 1755661, 334318,
    960968, 858176, 5440994, 1350082, 296418, 3447266, 2398702, 4021634, 6099328, 2988096,
    2658688, 869760, 2855296, 4002316, 2857024, 2868616, 298466, 298472, 632296, 1904130, 1918347,
    4015628, 399682, 2922957, 1246694, 3344704]
/-- Ordered certificate data `quadCut3r1x7_cuts_t1` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t1 : List Nat :=
  [2559499, 4661771, 724491, 1778187, 4930059, 1445387, 2967873, 3075498, 824515, 952517]
/-- Ordered certificate data `quadCut3r1x7_cuts_t2` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t2 : List Nat :=
  [696806, 2872807, 2872839, 696614, 775463, 2872809, 2394340, 166018, 166116, 4033058, 4032930,
    2001314, 4124066, 268582, 268777, 696809, 696613, 1708361]
/-- Ordered certificate data `quadCut3r1x7_cuts_t3` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t3 : List Nat :=
  [295394, 524776, 927201, 666058, 856393, 3887523, 854145, 854433, 492836, 689446, 2396708,
    526792, 397601, 926120, 672264, 840200, 839936, 840136, 5030414, 3949000]
/-- Ordered certificate data `quadCut3r1x7_cuts_t4` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t4 : List Nat :=
  [4328805, 4361573, 2265445, 1578341, 1676741, 4361675, 164300, 2986147, 4328803, 2264419,
    2265477, 2264515, 790917, 3806597, 902535, 1936578, 1379522, 2432194, 2992582, 1714592,
    2701472, 2566592, 3746240, 2701760, 5839305, 2566560, 2701728, 3750309, 1485248, 3746249,
    2828749, 1784269, 3844553, 2822693, 3004481, 3004609, 724162, 907458, 951488, 4105568, 970944,
    627215, 201193, 1677829, 839176, 5102114, 3019297, 1216963, 3004961, 466439, 625927, 3782919,
    838919, 461160, 839175, 461323, 834823, 825863, 494855, 3651847, 625925, 3017988]
/-- Ordered certificate data `quadCut3r1x7_cuts_t5` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t5 : List Nat := [2693284,3344801,735681,730561,98627]
/-- Ordered certificate data `quadCut3r1x7_cuts_t6` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t6 : List Nat :=
  [2934085, 789858, 2986208, 2986375, 702496, 840929, 2930158, 838126, 943553, 1652197, 1648108,
    735593, 2231689, 796196, 132652, 2832672, 723238, 331145, 2566537, 2985355, 886178, 723041,
    2828648, 469353, 1780073, 2828584, 820487, 943464, 4656480, 821511, 5309668, 1115655, 461319,
    625164, 2164232]
/-- Ordered certificate data `quadCut3r1x7_cuts_t7` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t7 : List Nat :=
  [908834, 1957026, 810373, 3802210, 828707, 1713646, 595470, 2758158]
/-- Ordered certificate data `quadCut3r1x7_cuts_t8` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t8 : List Nat :=
  [4084898, 404871, 2669954, 561313, 1824264, 1409188, 1615272, 2298376, 1348104, 2925829,
    3040549, 3024133, 3019010, 299525, 299269, 1249794, 2752902, 796934, 3713280, 4005952, 336128,
    4067621, 268810, 263693]
/-- Ordered certificate data `quadCut3r1x7_cuts_t9` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t9 : List Nat :=
  [426244, 438532, 762369, 1805831, 336391, 762375, 434503, 2565613, 426436, 1345760, 2395584,
    2626946, 870790, 3036450, 467041, 5674370]
/-- Ordered certificate data `quadCut3r1x7_cuts_t10` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t10 : List Nat :=
  [402660, 402919, 1444100, 931077, 662016, 723464, 1706505, 1476869, 655744, 2230792, 725512,
    2764297, 1684938, 2725256, 1719808, 1578370, 809315, 3839362, 3850626, 958946]
/-- Ordered certificate data `quadCut3r1x7_cuts_t11` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t11 : List Nat := [1676748,806337,3821004,637153]
/-- Ordered certificate data `quadCut3r1x7_cuts_t12` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t12 : List Nat :=
  [2918957, 1486246, 2431520, 3211718, 697761, 2790849, 1790377, 2823625, 2838985, 2840013,
    4898305, 464321, 792001, 705892, 1988001, 2263490, 2594241, 704672, 939169, 5048737, 854561,
    854573, 1791489, 3481825, 3031497]
/-- Ordered certificate data `quadCut3r1x7_cuts_t13` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t13 : List Nat :=
  [2694693, 3000869, 3801504, 2753952, 468225, 4864296, 4867496, 4078057, 2466081, 2564385,
    468257, 2567457, 2466305, 2564609, 2567681, 369161, 3613193, 3809801, 470537, 667145, 3815945,
    2603489, 4855305, 3277216, 3815944, 2762176, 501217, 4662760, 2359521, 2564321, 834023,
    672168, 797985, 942374, 1977737, 303561, 593318, 3742214, 2837890, 3739042, 5875010, 2827586,
    664010, 1680834, 631242, 5875146, 2823618, 2827714, 1789378, 696775, 5973450, 702976, 709069,
    709133, 1775049, 741837, 670153, 267721, 664009, 663881, 922818, 922918, 604352, 2561313,
    927016, 1349065, 1713609, 364672, 200034, 266720, 3613191, 2359328, 1515552, 2359520, 1515744,
    1516032, 369152, 700939, 4653569, 3615776, 1813889, 941446, 1516840, 368672, 1409537, 694795,
    792000, 791616, 4084105, 1674594, 730498, 730506, 3671501, 910467, 2626950, 2130214, 2262406,
    693771, 688651, 2822404, 1937668, 1956100, 692708, 2933126, 3413385, 5969351, 4923879,
    1483242, 5903810, 2630984, 725480, 2823394, 753894, 2827522, 2631048, 730504, 3679626, 168451,
    4931906, 533002, 729543, 529862, 532938, 737738]
/-- Ordered certificate data `quadCut3r1x7_cuts_t14` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t14 : List Nat :=
  [2933160, 842253, 892099, 597539, 892451, 1952291, 892454, 532002, 892450, 2806053, 709093,
    709097, 1737185, 671904, 655648, 1351141, 2399392, 468448, 1351146, 2825706, 2399552, 1351136,
    728549, 1987017, 1748257, 938437, 5984713, 2463113, 527424, 363584, 461888, 470080, 700612,
    404836, 699748, 700772, 3515873, 700900, 700902, 700907, 535616, 400548, 786913, 695460,
    1744389, 868909, 671008, 1807808, 4855145, 2757920, 1709504, 774592, 698851, 1779074, 698860]
/-- Ordered certificate data `quadCut3r1x7_cuts_t15` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t15 : List Nat :=
  [887971, 1638498, 903715, 4718978, 526760, 466081, 695457, 2794657, 702625, 3448069, 3679493,
    702753, 2762213, 702953, 668165, 4731400, 2696645, 2762181, 2762222, 2556193, 2794785,
    1757673, 3541509, 657925, 4855310, 674318, 5998918, 2755018, 526858, 657930, 2755086, 768518,
    533992, 2603297, 1743206, 2801121, 2556417, 491809, 1245478, 3014950, 2800929, 2791785,
    841065, 1751553, 1752096, 1415691, 1987017, 1807819, 2755010, 933348, 673228, 65793, 524545,
    526593, 721192, 2396420, 3843595, 819494, 1992900, 1993190, 2916870]
/-- Ordered certificate data `quadCut3r1x7_cuts_t16` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t16 : List Nat :=
  [3937606, 660874, 2130336, 2720160, 2691232, 2738592, 2691493, 2687232, 524352, 539808, 397701,
    1642885, 602501, 4788652, 2822529, 733573, 3443969, 590152, 590216, 1811777, 1245378, 918018,
    928264, 945666, 328200, 655880, 1966600, 872968, 2228482, 2982408, 4042817, 4042945, 3539138,
    2994370, 4043009, 2494722, 2490630, 2949382, 4030726, 2994438, 910593, 908801, 6148616,
    590183, 597412, 859492, 973359, 1779176, 960047, 2836961, 2827809, 723265, 4826433, 2827585,
    4934977, 5875016, 641505, 3886561, 3778024, 3778026, 3886570, 4495905, 4937093, 662724,
    561605, 559555, 2755873, 500007, 1756615, 629956, 1445316, 1880516, 825607, 667908, 831748,
    839940, 834787, 820708]
/-- Ordered certificate data `quadCut3r1x7_cuts_t17` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t17 : List Nat :=
  [2984328, 336167, 1619432, 3907879, 434439, 772391, 596359, 3414439, 2723202, 897418, 856320,
    1804609, 2869473, 875841, 5172385, 4048293, 1853794, 869827, 6047874, 2949448, 906565, 689536,
    937216, 428224, 944610, 936130, 3033378, 2869569, 641346, 3899719, 3408423, 2820417]
/-- Ordered certificate data `quadCut3r1x7_cuts_t18` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t18 : List Nat :=
  [884960, 2566439, 2767141, 2429223, 891936, 731465, 961857, 3052007, 2929120, 2949382, 3881481,
    3477766, 4925734, 2429224, 329990, 695789, 2399653, 4072872, 892325, 4006944, 873856, 1451491,
    5966017, 3314158, 961921, 689536, 854337, 892193]
/-- Ordered certificate data `quadCut3r1x7_cuts_t19` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t19 : List Nat :=
  [2940101, 832774, 2972869, 2959686, 829634, 1871106, 4630822, 5091649, 3771720, 5016833,
    5022978, 396609, 6131009, 5022982, 594275, 832742, 363841, 2461001, 4826374, 2936070, 1944897,
    3977409, 3476906, 1674728, 3901766, 1837473, 2427306, 4959559]
/-- Ordered certificate data `quadCut3r1x7_cuts_t20` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t20 : List Nat :=
  [890275, 526886, 2820646, 1786406, 2771366, 4929062, 739878, 2635309, 603693, 606765, 2624046,
    1684905, 529869, 4622889, 1477162, 1720742, 1783337, 529827, 433709, 1959174, 3042566, 945346,
    884994, 1966338, 5139714, 5139746, 1988901, 1988902, 2758051, 5905827, 2757891, 2758056,
    2906472, 662626, 656482, 1719554, 597408, 5905504, 662720, 604513, 2770278, 2771371]
/-- Ordered certificate data `quadCut3r1x7_cuts_t21` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t21 : List Nat :=
  [826793, 531881, 4117995, 639363, 808419, 1770626, 1773828, 3919235]
/-- Ordered certificate data `quadCut3r1x7_cuts_t22` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t22 : List Nat :=
  [839181, 878122, 4628013, 2924077, 5781037, 5030445, 878128, 2931242, 866858, 2964014, 1917480,
    2918955, 2975275, 2525730, 1941026, 428589, 2996354, 3881448, 3651778, 2822403, 738563,
    2996482, 2658499, 2733478, 871942, 6108710, 636097, 1782977, 636321, 1690027, 975274, 1886635,
    6198601, 3064233, 2700715, 5444904, 2930082, 6198793, 6198794, 2930210, 968194, 6210754,
    6198562, 6198594, 824744, 2332162, 3710466, 4766210, 2767042, 3056002, 794952, 2900296]
/-- Ordered certificate data `quadCut3r1x7_cuts_t23` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_t23 : List Nat :=
  [910893, 5917094, 2689574, 2935341, 2624038, 2703910, 4801069, 2933293, 821798, 1881645,
    1280194, 1640870, 1641005, 756264, 4359529, 723368, 4065472, 969126, 950698, 2962980, 594336,
    597414, 2771371, 1888683, 2853089, 755969, 1352072, 1825025, 3868935, 3869031, 2820456]

private theorem ok_t0 : validCell 18 30 moves L1 L2 7 0 quadCut3r1x7_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 7 1 quadCut3r1x7_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 7 2 quadCut3r1x7_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 7 3 quadCut3r1x7_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 7 4 quadCut3r1x7_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 7 5 quadCut3r1x7_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 7 6 quadCut3r1x7_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 7 7 quadCut3r1x7_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 7 8 quadCut3r1x7_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 7 9 quadCut3r1x7_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 7 10 quadCut3r1x7_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 7 11 quadCut3r1x7_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 7 12 quadCut3r1x7_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 7 13 quadCut3r1x7_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 7 14 quadCut3r1x7_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 7 15 quadCut3r1x7_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 7 16 quadCut3r1x7_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 7 17 quadCut3r1x7_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 7 18 quadCut3r1x7_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 7 19 quadCut3r1x7_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 7 20 quadCut3r1x7_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 7 21 quadCut3r1x7_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 7 22 quadCut3r1x7_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 7 23 quadCut3r1x7_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x7_cuts_r1_x7` for the quad cut3r1x7 case. -/
noncomputable def quadCut3r1x7_cuts_r1_x7 : List (List Nat) :=
  [quadCut3r1x7_cuts_t0, quadCut3r1x7_cuts_t1, quadCut3r1x7_cuts_t2, quadCut3r1x7_cuts_t3,
    quadCut3r1x7_cuts_t4, quadCut3r1x7_cuts_t5, quadCut3r1x7_cuts_t6, quadCut3r1x7_cuts_t7,
    quadCut3r1x7_cuts_t8, quadCut3r1x7_cuts_t9,
    quadCut3r1x7_cuts_t10, quadCut3r1x7_cuts_t11, quadCut3r1x7_cuts_t12, quadCut3r1x7_cuts_t13,
      quadCut3r1x7_cuts_t14, quadCut3r1x7_cuts_t15, quadCut3r1x7_cuts_t16, quadCut3r1x7_cuts_t17,
      quadCut3r1x7_cuts_t18,
    quadCut3r1x7_cuts_t19, quadCut3r1x7_cuts_t20, quadCut3r1x7_cuts_t21, quadCut3r1x7_cuts_t22,
      quadCut3r1x7_cuts_t23]

theorem cut_r1_x7 : validRepRound 18 30 moves L1 L2 7 quadCut3r1x7_cuts_r1_x7 = true := by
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
