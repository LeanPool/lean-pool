/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x9 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x9_cuts_t0` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t0 : List Nat :=
  [832736, 1382656, 2365568, 2365760, 2365764, 664100, 829664, 2431304, 738500, 2966724, 874692,
    5064134, 1776934, 6117670, 5836196, 1867939, 727558, 907558, 2890178, 858566, 1922502, 661958,
    1921478, 563712, 4935974, 1790406, 4020678, 3807689, 924174, 858406, 5067046, 1721798, 868806]
/-- Ordered certificate data `quadCut3r1x9_cuts_t1` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t1 : List Nat :=
  [2917924, 838180, 2758977, 956929, 3063203, 494054, 66017, 461286, 2603494, 393345, 897344,
    737312, 3879361, 399809, 865738, 669130, 1641860, 65665, 133606, 463334, 5169313, 969221,
    969889, 236041]
/-- Ordered certificate data `quadCut3r1x9_cuts_t2` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t2 : List Nat :=
  [1752515, 840036, 675240, 1704456, 905735, 4594091, 1644971, 3748267, 600491, 3807693, 1678656,
    2735424, 3640778, 2589126, 2722121]
/-- Ordered certificate data `quadCut3r1x9_cuts_t3` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t3 : List Nat :=
  [536736, 400933, 3808810, 2758979, 956931, 3053664, 3376677, 596291, 1645891, 3643718, 957891,
    472618, 3881515, 497984, 2530858, 3644970, 2602538, 1554986, 3817002, 637323, 2969059,
    1835535, 33295, 3067270, 1653131, 6139137, 897384, 623078, 3677376, 891331, 531904, 531910,
    235968, 2889920, 793926, 4005190, 2792544, 197056, 432577, 2523662, 3850688, 2785728, 3873216,
    2840000]
/-- Ordered certificate data `quadCut3r1x9_cuts_t4` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t4 : List Nat :=
  [2933288, 3900675, 2858339, 636394, 2752897, 1521132, 2858211, 2860260, 4022467, 2974118,
    472323, 2569603, 472456, 4864392, 2564584, 98785, 2359777, 801187, 2973990, 5071273, 2895341,
    2556289, 2556385, 3608033, 597379, 2701804, 2871685, 2851206, 655753, 5603820, 4664812,
    3604940, 459246, 468424, 1516014, 3917059, 1891715, 1880456, 870883, 5071267, 1892643,
    3544456, 2468070]
/-- Ordered certificate data `quadCut3r1x9_cuts_t5` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t5 : List Nat :=
  [3054947, 1349155, 857536, 431648, 1946944, 1960256, 1278337, 4948353, 4660609, 4962689,
    5708225, 4653580, 504228, 2589165, 4948492, 6011404, 2569600, 819682, 763436, 2556294,
    3047906, 2556390, 6062566, 5028326, 1883426, 459138, 459234, 834018, 1883625, 1510927, 950758,
    2785766, 2949510, 465423, 367111, 2005519, 2013711, 1546665, 2014562, 494059, 2014569,
    5046498]
/-- Ordered certificate data `quadCut3r1x9_cuts_t6` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t6 : List Nat :=
  [2918757, 1891690, 634211, 1415530, 1813866, 5085536, 4037120, 4037130, 4037131, 2936165,
    629195, 1554914, 1960363, 760064, 2589163, 655747, 2752901, 2564578, 5156331, 3506668,
    1519084, 3684738, 459106, 2556290, 2621826, 1507723, 2556386, 1507819, 670082, 1720706,
    398789, 398821, 3014885, 328071, 2556391, 3736044, 5847532, 2925032, 1647086, 6076943,
    3902628, 3073379, 4089390, 3018180, 979403, 870926, 823755, 3073483, 2697742]
/-- Ordered certificate data `quadCut3r1x9_cuts_t7` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t7 : List Nat :=
  [1809770, 463375, 1519142, 801327, 2887073, 6098337, 2362829, 2365901, 2955686, 861606, 658893,
    3050921, 2963949, 4012225, 462241, 866721, 2963878, 462285, 866790, 2767143, 262602, 2392458,
    2359790, 2767239, 468361, 1718665, 1573284, 2621924, 1573357, 2931168, 3608108, 459145,
    459241, 524777, 539113, 754157, 770541, 1281577, 2760005, 3612005, 2563434, 466405, 2563562,
    466411, 2758976, 2764101, 3677504, 1314345, 5144969, 3047683, 6201640, 4006313, 962088,
    3047715, 2695464, 950664, 361000, 786791, 295363, 1933763, 894403, 2006307, 1606124, 1620460,
    4724800, 2998336, 661728, 671968, 2294274, 196672, 524352, 524512, 2294144, 465287, 2294272,
    858624, 872672, 3021312]
/-- Ordered certificate data `quadCut3r1x9_cuts_t8` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t8 : List Nat :=
  [3906955, 1708229, 959848, 960939, 297322, 2593125, 965989, 767362, 657769, 774438, 430306,
    889319, 670182, 942144]
/-- Ordered certificate data `quadCut3r1x9_cuts_t9` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t9 : List Nat :=
  [977189, 361799, 4719943, 525536, 3712526, 2562574, 866830, 853550, 525871, 2660878, 3343920,
    866857]
/-- Ordered certificate data `quadCut3r1x9_cuts_t10` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t10 : List Nat :=
  [4046219, 4111755, 4124043, 867872, 869920, 2667041, 1618241, 3715616, 1541217, 4111851,
    2723328, 625728, 626178, 626188, 269632, 958784]
/-- Ordered certificate data `quadCut3r1x9_cuts_t11` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t11 : List Nat :=
  [1821099, 501158, 3482821, 2599200, 864710, 404006, 3716581, 2392390, 2925996, 4089325, 2400513,
    3750245, 2556291, 655489, 1704324, 3850720, 196705, 629186, 3944998, 2941478, 2925889,
    1877409, 917984, 6186401, 4089313, 828810, 2917568]
/-- Ordered certificate data `quadCut3r1x9_cuts_t12` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t12 : List Nat :=
  [867877, 703843, 5166435, 499235, 1919136, 462380, 470572, 3615114, 331012, 1992996, 1936737,
    2197634, 330082, 3975330, 5835906, 3975522, 829797, 872870, 2937127, 5037351, 3812808,
    1883623, 1681762, 1690091, 494818, 2919911, 4103395, 4124962, 929062, 3076585, 945446, 855554,
    863526, 707877]
/-- Ordered certificate data `quadCut3r1x9_cuts_t13` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t13 : List Nat :=
  [1445410, 3648577, 2927681, 2669922, 2501697, 3649601, 6074891, 3446115, 2498052, 1183237,
    2925925, 4064800, 267360, 361696, 3639489, 3871010, 823810, 1774082, 1890818, 725513, 4599010,
    1552775, 2501857, 2601346, 493921, 234979]
/-- Ordered certificate data `quadCut3r1x9_cuts_t14` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t14 : List Nat :=
  [834789, 3030245, 943333, 5932580, 2800169, 573997, 331010, 199940, 200228, 5443112, 959817,
    2360615, 2985505, 503171, 2459014, 2819532, 765478, 3989536, 789793, 429345, 3984576, 1838112,
    4082976, 4087968, 429509, 2887109, 800197, 820544, 4089152, 2887104, 2531781]
/-- Ordered certificate data `quadCut3r1x9_cuts_t15` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t15 : List Nat :=
  [703849, 841065, 568385, 1879585, 867748, 5152099, 3579139, 472324, 2660481, 234755, 431363,
    566689, 1880580, 569409, 2697538, 864546, 864321, 2006467, 3986890, 2020810]
/-- Ordered certificate data `quadCut3r1x9_cuts_t16` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t16 : List Nat := [957795,721223,1907248]
/-- Ordered certificate data `quadCut3r1x9_cuts_t17` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t17 : List Nat :=
  [2658821, 3065359, 940064, 940129, 2660805, 1939909, 2529733, 2231586]
/-- Ordered certificate data `quadCut3r1x9_cuts_t18` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t18 : List Nat :=
  [695843, 3376679, 695842, 1487399, 1453382, 699523, 695854, 3774528, 1789184, 196866, 622850,
    628994, 198946, 196865, 559400, 919088, 1410342, 2459174, 919078, 3507760, 3026480, 1410569,
    1410601, 564647, 4082944, 656905, 460301, 3016107, 969195, 2015716, 601582, 2701772, 798247,
    438496, 400614, 438816, 530694, 1683648, 1449184, 864448, 2333088, 3774752, 3774760, 1680809]
/-- Ordered certificate data `quadCut3r1x9_cuts_t19` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t19 : List Nat :=
  [769280, 2598432, 502880, 505389, 867488, 800301, 1907238, 965728, 4013600, 867877, 858670,
    504131, 961632, 819686, 459245, 754983, 761257, 3442023, 569442, 3936416, 886021, 978181,
    885184, 2991560, 561216, 561312, 804000, 5052934, 1613063, 874726, 5970113]
/-- Ordered certificate data `quadCut3r1x9_cuts_t20` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t20 : List Nat :=
  [2602305, 2995521, 297156, 493764, 500932, 1751302, 3641506, 2588866, 496037, 2593190, 2588802,
    2588868, 2898340, 2560426, 2228674, 786884, 3936710, 2865413, 754116, 493699, 4951593, 465253,
    786562, 1850498, 1835458, 65988, 756164, 788932, 3956164, 2731553, 1282370, 2920777, 2923616,
    2665764, 935204, 945673, 1994250]
/-- Ordered certificate data `quadCut3r1x9_cuts_t21` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t21 : List Nat :=
  [3030343, 3056995, 2003339, 3482947, 3482944, 337280, 1550727, 1451530, 5743713, 4695361,
    4662721, 1449482, 1350977, 2596161, 3614209, 3843555, 5744106, 4700609, 5744067, 4695498,
    3849763, 4695523, 5946851, 2599136, 5744064, 504362, 3652142, 1350819, 1547427, 4695203,
    2399557, 2596165, 5743941, 3843523, 2601283, 504228, 301568, 1513985, 2601379, 500865,
    5743969, 501092, 3646881, 2500004, 501156, 501163, 504235, 1385863, 337120, 500960, 1811744,
    2599296, 2598343, 1816867, 841095, 493764, 295338, 133546, 599203, 1653923, 2399330, 2399394,
    1645731, 2804035, 499178, 302607, 703817, 2801129, 499017, 1547753, 302562, 302565, 826691,
    837955, 841027, 597317, 605509, 1547749, 499237]
/-- Ordered certificate data `quadCut3r1x9_cuts_t22` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t22 : List Nat :=
  [5743937, 1574445, 501187, 2621990, 721126, 799049, 2556456, 760328, 5575170, 4087872, 4088256,
    3039682, 567779, 2865670, 964769, 470305, 5017890, 3050785, 3050913, 134569, 953769, 4089120,
    3051938, 959981, 801952, 2941344, 2231712]
/-- Ordered certificate data `quadCut3r1x9_cuts_t23` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_t23 : List Nat :=
  [3745219, 3737027, 1451331, 3816842, 821344, 822304, 5027936, 843041, 462208, 98689, 2860425,
    3909000, 3908904, 3974633, 822528, 2919681, 3974400, 1877288, 669952, 3684839, 2556390,
    726542, 2835842, 968066, 2789802, 804398, 3969122, 1991177, 3932674, 906755, 906762, 951842]

private theorem ok_t0 : validCell 18 30 moves L1 L2 9 0 quadCut3r1x9_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 9 1 quadCut3r1x9_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 9 2 quadCut3r1x9_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 9 3 quadCut3r1x9_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 9 4 quadCut3r1x9_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 9 5 quadCut3r1x9_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 9 6 quadCut3r1x9_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 9 7 quadCut3r1x9_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 9 8 quadCut3r1x9_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 9 9 quadCut3r1x9_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 9 10 quadCut3r1x9_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 9 11 quadCut3r1x9_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 9 12 quadCut3r1x9_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 9 13 quadCut3r1x9_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 9 14 quadCut3r1x9_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 9 15 quadCut3r1x9_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 9 16 quadCut3r1x9_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 9 17 quadCut3r1x9_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 9 18 quadCut3r1x9_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 9 19 quadCut3r1x9_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 9 20 quadCut3r1x9_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 9 21 quadCut3r1x9_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 9 22 quadCut3r1x9_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 9 23 quadCut3r1x9_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x9_cuts_r1_x9` for the quad cut3r1x9 case. -/
noncomputable def quadCut3r1x9_cuts_r1_x9 : List (List Nat) :=
  [quadCut3r1x9_cuts_t0, quadCut3r1x9_cuts_t1, quadCut3r1x9_cuts_t2, quadCut3r1x9_cuts_t3,
    quadCut3r1x9_cuts_t4, quadCut3r1x9_cuts_t5, quadCut3r1x9_cuts_t6, quadCut3r1x9_cuts_t7,
    quadCut3r1x9_cuts_t8, quadCut3r1x9_cuts_t9,
    quadCut3r1x9_cuts_t10, quadCut3r1x9_cuts_t11, quadCut3r1x9_cuts_t12, quadCut3r1x9_cuts_t13,
      quadCut3r1x9_cuts_t14, quadCut3r1x9_cuts_t15, quadCut3r1x9_cuts_t16, quadCut3r1x9_cuts_t17,
      quadCut3r1x9_cuts_t18,
    quadCut3r1x9_cuts_t19, quadCut3r1x9_cuts_t20, quadCut3r1x9_cuts_t21, quadCut3r1x9_cuts_t22,
      quadCut3r1x9_cuts_t23]

theorem cut_r1_x9 : validRepRound 18 30 moves L1 L2 9 quadCut3r1x9_cuts_r1_x9 = true := by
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
