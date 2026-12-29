/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r2x11 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut6r2x11_cuts_t0` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t0 : List Nat :=
  [2627013, 868805, 3008962, 3978828, 4661728, 2931072, 2365928, 5773802, 3577454, 4044398,
    2991683, 3546658, 2397774, 5674574, 864486, 868512, 3748164, 3748162, 5051848, 4494595,
    438690, 3716522, 964010, 865741, 2663786, 5846340, 3446211, 2995652, 2996676, 4043906,
    2996548, 898466, 2995620, 903490, 3446339, 3613184, 1614336, 3717632, 3613199, 3711503,
    3717647, 2299464, 2931296, 2967881, 3937737, 3347747, 866762, 800196, 4986441, 2299470,
    2889294, 3584130, 2996354, 2535844, 2561475, 2563554, 1940962, 2996706, 2492975, 465476,
    5641805, 4633165, 471533]
/-- Ordered certificate data `quadCut6r2x11_cuts_t1` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t1 : List Nat :=
  [527909, 3706405, 4360782, 3008962, 3972480, 3774031, 2659938, 3314286, 884866, 2561614,
    3707490, 2265702, 3709547, 4012416, 3672654, 4753998, 5783013, 6198894, 3709483, 2660977,
    1906118, 2263500, 202348, 4966001, 6142082, 5096802, 5816945, 930310, 1848775, 2954698,
    431554, 2889027, 6197729, 5445230, 957038, 4396655, 4856431, 663009, 3344974, 4122080, 866560,
    3644897, 826860, 890315, 1842404, 900450, 900454, 1948736, 900448, 1621184, 900288, 3641706,
    889026, 569963, 2497132, 3709548, 4395370, 199210, 199212, 2497068, 5804386, 3313858, 4035778,
    2987462, 3377569, 562562, 4000238, 494122, 3314274, 4395631, 1447538, 1448562, 4003310,
    3803713, 977390, 3643946, 3709484, 856558, 399953, 3314287]
/-- Ordered certificate data `quadCut6r2x11_cuts_t2` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t2 : List Nat :=
  [2633292, 822657, 2755140, 4463214, 5053038, 1908334, 4006510, 3580398, 1619554, 432750, 563819,
    2737771, 1281409, 2955712, 1246368, 858563, 1814723, 1814659, 1312067, 1281537, 1148431,
    1705487, 5020229, 3808848, 98691, 656899, 663055, 4103758, 3378800, 1711728, 1246735, 200207,
    2333264, 200303, 200304, 264650, 2755044, 264682, 559620, 2755076, 673284, 2164234, 2198031,
    231951, 2755087, 2755152, 2761316, 3054194, 3055040, 6097354, 2957770, 3279338, 3805775,
    6220398, 134767, 660079, 2757234, 3999210, 4000234, 2953706, 2957802, 856558, 5054958,
    5506570, 6096394, 264714, 2957834, 1902095, 4018703, 201326, 5053888, 233071, 197952, 858432,
    853315, 858435, 197957, 958016, 919088, 3834409, 2789931, 2759236, 2759268, 2770532, 661988]
/-- Ordered certificate data `quadCut6r2x11_cuts_t3` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t3 : List Nat :=
  [890113, 861643, 2987393, 2495873, 2994561, 2994273, 2299468, 4495947, 563819, 235118, 4038082,
    4429420, 3544451, 5063111, 868576, 301154, 5643394, 433474, 433476, 3381858, 301411, 2360847,
    3009104, 2967120, 902736, 935394, 3546594, 5086690, 4043234, 1942979, 1947040, 4039183,
    5084752]
/-- Ordered certificate data `quadCut6r2x11_cuts_t4` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t4 : List Nat :=
  [2531943, 767591, 2940512, 4593218, 2998831, 2994722, 2265672, 5673545, 768163, 767202, 2630254,
    2933358, 2928102, 3615104, 2466415, 5775983, 3915081, 4891114, 705121, 3842666, 3412591,
    3842671, 3651873, 3651872, 2933345, 3412294, 3514982, 766569, 2929216, 5710351, 2928672,
    4733455, 471632, 3981344, 3514854, 539136, 836096, 2933249, 2929249, 2499174, 770672, 3684384,
    2636289, 2501184, 1878592, 3608140, 397793, 4956776, 2731369, 4563206, 3785225, 934409,
    4734241, 2928929, 834848, 2994626, 3544482, 1676706, 3781026, 2496077, 2725453, 2732621,
    2363880]
/-- Ordered certificate data `quadCut6r2x11_cuts_t5` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t5 : List Nat :=
  [3581487, 887332, 2821601, 4362862, 4952686, 2856558, 1813102, 1378852, 2855522, 1179874,
    758374, 1688000, 529006, 2627186, 627147, 2737611, 3933578, 2890123, 740769, 2822593, 2822625,
    2823617, 2837953, 2857545, 2824783, 626081, 2821537, 2195881, 725569, 1114701, 1770061,
    133710, 133581, 2821613, 1180237, 133709, 5996969, 2821697, 3899977, 3903049, 1802829,
    3246669, 331341, 2821709, 731725, 2873933, 6000233, 4953714, 760434, 4067822, 3873262,
    3345993, 727630, 201326, 1915075, 1915073, 950700, 1378724, 721318, 753958, 758050, 1212710,
    5083623, 3877357, 3475917, 1780173, 67110, 3025519, 2429421, 167497, 167529, 131362, 758054,
    131367, 199246, 928226, 330318, 4958818, 3025506, 2856553, 6184558, 5407145, 167337, 2856361,
    2856521]
/-- Ordered certificate data `quadCut6r2x11_cuts_t6` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t6 : List Nat :=
  [428423, 3770759, 4460143, 2940512, 4041250, 2662991, 2728384, 2366062, 3912226, 2526831,
    4820591, 4798023, 820256, 3774912, 3547759, 2365891, 3772875, 6169198, 3772811, 2724300,
    5066188, 266798, 1811043, 2362993, 5879244, 6074400, 5033312, 1747105, 837984, 837987,
    2859625, 828011, 3414112, 825440, 3973216, 637387, 2925155, 3476996, 5871968, 593289, 3414464,
    1511918, 1516014, 631328, 3609134, 2724398, 4395598, 2854514, 731716, 3870180, 2231919,
    2859634, 4091458, 4919886, 941682, 760434, 4461134, 2366030, 134537, 3740041, 2560556,
    2724396, 463340, 1886272, 837986, 1689698, 837730, 3742057, 5443945, 134700, 965027, 1753701,
    533088, 2793766, 6167108, 4461166, 922222, 766210, 3746372, 895569]
/-- Ordered certificate data `quadCut6r2x11_cuts_t7` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t7 : List Nat :=
  [827652, 765547, 2925092, 2564644, 2931236, 2930884, 3412527, 4961893, 767138, 627147, 4559339,
    336494, 4530734, 3975776, 3613222, 3615296, 2922061, 5022189, 2940397, 2870765, 839149,
    5024320, 3979840, 1884674, 1879654, 364736, 5711904, 534816, 534817, 364902, 3477952, 970304,
    2261581]
/-- Ordered certificate data `quadCut6r2x11_cuts_t8` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t8 : List Nat := [830854,560712,429610,1707168,2658724]
/-- Ordered certificate data `quadCut6r2x11_cuts_t9` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t9 : List Nat := [838180,1871012,593444,822884]
/-- Ordered certificate data `quadCut6r2x11_cuts_t10` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t10 : List Nat :=
  [5609057, 366194, 232645, 953541, 5024965, 3510629, 961893, 363878, 4560129, 167270, 4560230,
    565643, 568715, 902539, 562534, 568678, 3415433, 564617, 663680, 4104320, 3808544, 3818788,
    262528, 269696, 1712516, 2760073, 2662788, 269600, 2662692, 3989100, 2957705, 872841, 607620,
    6102048, 4005249, 830048, 4056681, 1959205, 3008101, 5839968, 3786848, 4104745, 2866336,
    842912, 3005728, 2854432, 973984, 3005600, 3680777, 5095945, 2629924, 1714633, 664160, 655753,
    1514784, 3073184, 4123808, 2969761, 973856, 4114976, 4039273, 3918944, 3811849, 905509,
    2853920, 4033696, 3051045, 437638, 863627, 4099616, 4099232, 2770537, 958852]
/-- Ordered certificate data `quadCut6r2x11_cuts_t11` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t11 : List Nat := [1905793,2671140,2966052,869761,673321]
/-- Ordered certificate data `quadCut6r2x11_cuts_t12` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t12 : List Nat := [894499,526729,1771746,2726401,625128]
/-- Ordered certificate data `quadCut6r2x11_cuts_t13` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t13 : List Nat :=
  [5546436, 303598, 329955, 919779, 5088483, 297315, 3447143, 927079, 264547, 4497763, 4497668,
    628267, 632363, 839211, 631139, 632163, 3479082, 633386, 726081, 3019841, 3886401, 3877186,
    1775137, 165410, 333346, 2828842, 2725185, 333122, 3009070, 2725409, 2856490, 776746, 638497,
    6006914, 892354, 3910180, 4056522, 1959239, 3007943, 2951298, 2951554, 2967778, 2974946,
    2975042, 4068746, 3967202, 3017095, 4089058, 944354, 2873572, 4065666, 911586, 3042530,
    4065506, 534051, 763435, 2837962, 722474, 923169, 5744834, 3718338, 944258, 4078978, 3970506,
    4015298, 3579306, 3874218, 5027242, 1777258, 842055, 726466, 2528577, 1452354]
/-- Ordered certificate data `quadCut6r2x11_cuts_t14` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t14 : List Nat := [900481,1935585,493953,887233]
/-- Ordered certificate data `quadCut6r2x11_cuts_t15` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t15 : List Nat := [1810561,2733441,2864513,773668,740746]
/-- Ordered certificate data `quadCut6r2x11_cuts_t16` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t16 : List Nat :=
  [3613923, 4662403, 298208, 3613924, 5647557, 2395364, 3607780, 362693, 755909, 2862277, 3911877,
    866565, 402694, 503406, 1314184, 2854277, 1417707, 827884, 2862693, 4730475, 3876195, 4926822,
    3443939, 3607779, 592356, 2701636, 6117763, 604650, 2701764, 940419, 2961005, 3977600,
    3977601, 3981868, 3026545, 5025824, 2637409, 1519215, 5975599, 3514991, 3912300, 2863136,
    2863713, 6015302, 3539233, 1683747, 1814118, 2603616, 2603040, 505952, 2603105, 2556001,
    1977894, 3878502, 3026534, 2866784, 2466406, 2466278, 2866208, 762470, 369094, 2862702,
    2866798, 1548774, 2863264, 1817760, 2603392]
/-- Ordered certificate data `quadCut6r2x11_cuts_t17` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t17 : List Nat :=
  [2661998, 2690211, 1385932, 606600, 868744, 5065031, 568776, 2966984, 4013480, 867848]
/-- Ordered certificate data `quadCut6r2x11_cuts_t18` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t18 : List Nat :=
  [640456, 770664, 773736, 5089900, 2801033, 2597417, 3844716, 1813100, 5101164, 1821028, 900685,
    2997869, 910957, 5089701, 910757, 910949, 2933355, 805218, 3002884, 4041296, 2761188, 1888420,
    4040997, 2992554, 4696684, 2869610, 2866792, 2603629, 6138016, 3006053, 6142560, 4697705,
    3649065, 3849836]
/-- Ordered certificate data `quadCut6r2x11_cuts_t19` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t19 : List Nat := [3842508,696713,1611141,703948]
/-- Ordered certificate data `quadCut6r2x11_cuts_t20` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t20 : List Nat :=
  [2501829, 5711075, 3550369, 362658, 4598977, 298211, 855267, 4007139, 2963683, 2459809, 3541153,
    470275, 766215, 599662, 1215016, 2958791, 4629963, 2951719, 1349195, 890449, 4859235, 6110499,
    3605828, 1620294, 2699714, 1910211, 2699394, 602306, 2699460, 2491588, 2008451, 3810755,
    3057091, 3057100, 2967682, 2968002, 5908044, 2397774, 1451598, 2397635, 2397763, 2963586,
    2963682, 1919202, 2963908, 2699810, 1644099, 300643, 4007534, 4016750, 2860558, 2700740,
    857539, 3812710, 2459845, 2492613, 495169, 2601249, 6017574, 504393, 2601569, 971302, 4045348,
    2995756, 5093506, 4045346, 2964014]
/-- Ordered certificate data `quadCut6r2x11_cuts_t21` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t21 : List Nat :=
  [865736, 869832, 640616, 5021230, 2692490, 2902570, 2891310, 1908270, 5038638, 2964841, 2968008,
    3748366, 6069474, 2975175, 5021191, 3983886, 6074818, 4793802, 3745162, 3972423, 910791,
    910855, 910862, 2902574, 1916257, 838159, 2995659, 2924041, 703840, 3972589, 4791854, 2939297,
    2823745, 1956065]
/-- Ordered certificate data `quadCut6r2x11_cuts_t22` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t22 : List Nat :=
  [2730606, 1416817, 2590950, 772520, 3918344, 505384, 767528, 4963621, 632424, 2870888]
/-- Ordered certificate data `quadCut6r2x11_cuts_t23` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_t23 : List Nat := [3937905,792106,805489,1679911]

private theorem ok_t0 : validCell 20 30 moves L2 L3 11 0 quadCut6r2x11_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 20 30 moves L2 L3 11 1 quadCut6r2x11_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 20 30 moves L2 L3 11 2 quadCut6r2x11_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 20 30 moves L2 L3 11 3 quadCut6r2x11_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 20 30 moves L2 L3 11 4 quadCut6r2x11_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 20 30 moves L2 L3 11 5 quadCut6r2x11_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 20 30 moves L2 L3 11 6 quadCut6r2x11_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 20 30 moves L2 L3 11 7 quadCut6r2x11_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 20 30 moves L2 L3 11 8 quadCut6r2x11_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 20 30 moves L2 L3 11 9 quadCut6r2x11_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 20 30 moves L2 L3 11 10 quadCut6r2x11_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 20 30 moves L2 L3 11 11 quadCut6r2x11_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 20 30 moves L2 L3 11 12 quadCut6r2x11_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 20 30 moves L2 L3 11 13 quadCut6r2x11_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 20 30 moves L2 L3 11 14 quadCut6r2x11_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 20 30 moves L2 L3 11 15 quadCut6r2x11_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 20 30 moves L2 L3 11 16 quadCut6r2x11_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 20 30 moves L2 L3 11 17 quadCut6r2x11_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 20 30 moves L2 L3 11 18 quadCut6r2x11_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 20 30 moves L2 L3 11 19 quadCut6r2x11_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 20 30 moves L2 L3 11 20 quadCut6r2x11_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 20 30 moves L2 L3 11 21 quadCut6r2x11_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 20 30 moves L2 L3 11 22 quadCut6r2x11_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 20 30 moves L2 L3 11 23 quadCut6r2x11_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r2x11_cuts_r2_x11` for the quad cut6r2x11 case. -/
noncomputable def quadCut6r2x11_cuts_r2_x11 : List (List Nat) :=
  [quadCut6r2x11_cuts_t0, quadCut6r2x11_cuts_t1, quadCut6r2x11_cuts_t2, quadCut6r2x11_cuts_t3,
    quadCut6r2x11_cuts_t4, quadCut6r2x11_cuts_t5, quadCut6r2x11_cuts_t6, quadCut6r2x11_cuts_t7,
    quadCut6r2x11_cuts_t8, quadCut6r2x11_cuts_t9,
    quadCut6r2x11_cuts_t10, quadCut6r2x11_cuts_t11, quadCut6r2x11_cuts_t12,
      quadCut6r2x11_cuts_t13, quadCut6r2x11_cuts_t14, quadCut6r2x11_cuts_t15,
      quadCut6r2x11_cuts_t16, quadCut6r2x11_cuts_t17, quadCut6r2x11_cuts_t18,
    quadCut6r2x11_cuts_t19, quadCut6r2x11_cuts_t20, quadCut6r2x11_cuts_t21,
      quadCut6r2x11_cuts_t22, quadCut6r2x11_cuts_t23]

theorem cut_r2_x11 : validRepRound 20 30 moves L2 L3 11 quadCut6r2x11_cuts_r2_x11 = true := by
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
