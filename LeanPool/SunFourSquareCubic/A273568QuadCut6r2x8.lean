/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r2x8 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut6r2x8_cuts_t0` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t0 : List Nat :=
  [4459009, 5714437, 2496039, 3544624, 267783, 5608967, 366128, 3550768, 2492928, 363009, 4559393,
    2568352, 3977376, 3967296, 337514, 3547651, 2502159, 397857, 1453615, 634416, 1682945, 634401,
    2722314, 2466305, 168165, 2594249, 501098, 623905, 3507492, 2917737, 2496672, 266760, 4592136,
    3547656, 2666757, 4559368, 3707400, 3514888, 5811720, 3510897, 1313283, 657923, 1921411,
    872963]
/-- Ordered certificate data `quadCut6r2x8_cuts_t1` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t1 : List Nat :=
  [4494722, 2462280, 3033474, 6205002, 3048005, 2019914]
/-- Ordered certificate data `quadCut6r2x8_cuts_t2` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t2 : List Nat :=
  [930914, 3972544, 437806, 929224, 5017927, 3981472, 3063968, 4089093, 5137733, 6066504, 3040584,
    1617445, 5124424, 3977472, 3982885, 536100, 362020, 1803689, 689579, 4969899, 3835435, 559621,
    559653, 1411626, 559664, 4065443, 4065667, 2951557, 5029316, 1411620, 1411632, 3027488,
    1449216, 5137866, 5129379]
/-- Ordered certificate data `quadCut6r2x8_cuts_t3` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t3 : List Nat :=
  [4758816, 5611552, 561312, 362944, 2361856, 363008, 568832, 5605902, 568864, 568880, 366026,
    5376512, 3412480, 2658816, 1413642, 2331136, 401929, 3718208, 365896, 5608904, 3413321,
    561184, 3508718, 1608196, 568480, 561313, 4065770, 561665, 561669, 565761, 3577290, 2534858,
    1348936, 496969, 500041, 2594250, 503242, 5811720, 568872, 3508784, 4763080, 568837, 568869,
    2936961, 3812612, 2361824, 568449, 568833, 365026, 559235, 4039168, 4042248, 2904641, 557575,
    262663, 2928072, 262768, 661064, 2666752, 1542592]
/-- Ordered certificate data `quadCut6r2x8_cuts_t4` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t4 : List Nat :=
  [434694, 641383, 2700811, 2738699, 6064654, 2733351, 2733409, 3777895, 2733415, 1477121, 625153,
    4826631, 2729483, 297486, 1477153, 2729317, 2729477, 833030, 5743973, 970021, 4622859,
    4819467, 2936331, 429609, 4950574, 6042913, 264718, 6070798, 6075745, 821761, 429603, 3984745,
    4080098, 773408, 628064, 3683875, 931307, 2014501, 740709, 2831915, 2897191, 2724198, 3978761,
    1870348, 1874444, 2925071, 363052, 264719, 2918927, 1979681, 1674633, 3968393, 6081929,
    2936203, 3978753, 264714, 3978763, 1887756, 931305, 2635311, 937289, 2728458, 3607052,
    2734604, 1882636, 437804, 2918795, 4819339, 2531689, 4825449, 4100516, 3683881, 966948,
    2892072, 5153064, 975144, 1485356, 2894381, 740645, 1713669, 666149, 675339, 669195, 427531,
    669193, 427369, 623977, 669032, 2531624, 3809576, 624139, 4076971, 3966347, 2918923, 5309835,
    3769739, 5604972, 2995625, 5781001, 4833801, 4621865, 3683888, 4819462, 67083, 1816109,
    636200, 636264, 636424, 264710, 2918919, 918889, 2721161, 791106]
/-- Ordered certificate data `quadCut6r2x8_cuts_t5` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t5 : List Nat :=
  [2857346, 3913097, 1815846, 767366, 1807654, 435561, 6003078, 435593, 763273, 5540396, 3581484,
    3909228, 1247784, 3344940, 5999148, 3447340, 6082059, 2870729, 2864588, 2737675, 2858377,
    625100, 3377708, 2831919, 559664, 5999116, 1776166, 5999152, 429605, 1481164, 4623913, 297485,
    4631085, 6002950, 2434604, 2759272, 334444, 6007340, 65830, 65961, 66153, 2785897, 3211885,
    1770086, 2949734, 2973286, 1802534, 776518, 688553, 688749, 428416]
/-- Ordered certificate data `quadCut6r2x8_cuts_t6` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t6 : List Nat :=
  [963944, 2864489, 2529672, 2864521, 3919241, 3919243, 4622857, 2853385, 2864649, 6010379,
    1816076, 1804812, 1810956, 166414, 3906156, 6016295, 2018663, 1673607, 756103, 3919239,
    1475083, 3899915, 5999148, 623051, 628238, 2733351, 832870, 428423, 623045, 1673671, 5016110,
    3579169, 199048, 2624012, 2635276, 1819148, 970345, 970347, 2734702, 4110948, 4622729,
    4819337, 199276, 3902060, 2733345, 2733409, 2903497, 2530595, 773504, 2530691, 2530697,
    800035, 2533664, 2837857, 5807395, 231980, 931171, 1983843, 437542, 5983591, 3783109, 199212,
    6003244, 438561, 2535817, 2732425, 629120, 4627841, 800099, 4116041, 3900937, 2853257,
    5309961, 3573257, 5408271, 4626793, 3774825, 3783115, 4074050, 932194, 2824554, 5118314,
    940394, 1675790, 2822734, 1908099, 856515, 865673, 871817, 624009, 871819, 427369, 623977,
    871753, 2726250, 4004202, 427401, 2805323, 951657, 2524683, 2853249, 4818379, 1887822,
    5715339, 4831627, 66953, 4622720, 3783116, 199040, 636233, 636266, 636298, 731556]
/-- Ordered certificate data `quadCut6r2x8_cuts_t7` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t7 : List Nat :=
  [6010249, 623043, 4817355, 2926091, 3984907, 2394638, 2930219, 428592, 1679920, 2936368, 826891,
    6070784, 2361870, 6064654, 494028, 6064588, 1843648, 6064652, 1887584, 839168, 5474830,
    2366990, 2727438, 2924047, 2602377, 3952238, 2925060, 1313226, 630283, 630121, 1879392,
    232012, 4821582, 6070592, 2957802, 3379726, 266767, 6066702, 2756064, 2937312, 2198095,
    1838560, 100843, 2985451, 100939, 100704, 844032, 888395, 888399, 1871200, 625158]
/-- Ordered certificate data `quadCut6r2x8_cuts_t8` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t8 : List Nat :=
  [1887746, 2626854, 3312934, 2602278, 496837, 496933, 6149697, 5101127, 2261344, 4555104, 622944,
    2463072, 628064, 634208, 2496000, 3516771, 2463232, 4599296, 366091, 3616235, 404995, 506149,
    5543205, 538976, 5608802, 4628774, 2637094, 4019760, 2970158, 1921584, 5063206, 4866601,
    2964998, 868905, 1921545, 873001, 4761697, 1878177, 1453219, 1915335, 2971150, 2971182,
    4052385, 6014465, 2868748, 1891713, 3582307]
/-- Ordered certificate data `quadCut6r2x8_cuts_t9` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t9 : List Nat :=
  [429351, 5674279, 2556257, 5680451, 634211, 5053668, 6110466, 2966052]
/-- Ordered certificate data `quadCut6r2x8_cuts_t10` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t10 : List Nat :=
  [4560164, 4361510, 2460966, 429350, 2463014, 431398, 437542, 2698630, 538918, 3675753, 5100961,
    5100967, 3506528, 4562275, 568416, 568675, 573795, 595333, 2463110, 4789638, 365961, 3313957,
    1815940, 2737504, 2567520, 1806563, 4690149, 1643683, 4823392, 2668896, 4051404, 2970158,
    1921484, 4864448, 5061067, 2770304, 670155, 1921419, 872907, 1720865, 3002926, 4051500,
    4052551, 3772709, 1891847, 6077831, 3980812]
/-- Ordered certificate data `quadCut6r2x8_cuts_t11` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t11 : List Nat :=
  [2624807, 5870853, 431397, 622945, 5877089, 4858945, 5915972, 2767298]
/-- Ordered certificate data `quadCut6r2x8_cuts_t12` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t12 : List Nat :=
  [4958465, 628270, 955946, 3909158, 969892, 2865347, 4077763, 5168387, 4119875, 6007112, 4119880,
    1545667, 5163336, 3918150, 3915203, 464322, 165314, 4031945, 886345, 6153801, 1869387, 493955,
    494019, 1214920, 494028, 3066310, 1214924, 1647942, 4965922, 3049635, 1214914, 4098565,
    5160099, 5168680, 2755075]
/-- Ordered certificate data `quadCut6r2x8_cuts_t13` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t13 : List Nat :=
  [501990, 4695398, 1542530, 498055, 501987, 501955, 2434438, 2599302, 502151, 4098664, 3312241,
    496835, 502147, 4560426, 2464104, 366120, 365896, 596363, 497100, 2669764, 3479942, 166278,
    2296198, 5572998, 497030, 1381768, 166438, 5409324, 497094, 4396262, 5739914, 497098, 3312076,
    497027, 497091, 4691498, 4021474, 4003138, 2296422, 496866, 497031, 333412, 3780136, 2725416,
    1416520, 563560, 568680, 562728, 2666024, 3840390, 3839370, 493730, 2972071, 2702662, 863658,
    1608230, 494977, 200065, 200172, 2856490]
/-- Ordered certificate data `quadCut6r2x8_cuts_t14` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t14 : List Nat :=
  [600519, 431564, 3741132, 3741292, 1644142, 166279, 4393351, 2299271, 5576135, 370785, 4560257,
    2698689, 366028, 3747276, 1480071, 2525576, 431559, 3742085, 233960, 3752131, 4800899,
    2869443, 3901702, 2689414, 366977, 3310946, 427367, 3900777, 3743939, 334218, 3742090,
    4794762, 2702659, 3347850, 5576074, 5739914, 3647882, 3479022, 2666027, 564520, 1247621,
    854405, 1921541, 872837]
/-- Ordered certificate data `quadCut6r2x8_cuts_t15` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t15 : List Nat :=
  [2430378, 6165928, 3060228, 5611012, 3018147, 1993128]
/-- Ordered certificate data `quadCut6r2x8_cuts_t16` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t16 : List Nat :=
  [4594223, 501057, 4046442, 5027168, 4621920, 1476203, 840075, 1476064, 435681, 438881, 1706540,
    2568581, 3545711, 3548641, 3548652, 4043372, 827884, 563494, 4856193, 4863555, 3975624,
    839940]
/-- Ordered certificate data `quadCut6r2x8_cuts_t17` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t17 : List Nat :=
  [6007244, 2764355, 2019913, 840992, 196903, 886211, 926306, 2359922, 5898825, 708896, 2919884]
/-- Ordered certificate data `quadCut6r2x8_cuts_t18` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t18 : List Nat :=
  [3001737, 3001801, 5681537, 5939593, 1683849, 5943689, 1756553, 1756617, 4900300, 2805196,
    1756745, 5880396, 4633196, 831849, 833129, 2936267, 4699761, 2995825, 2997873, 3985963,
    4049474, 945730, 1715793, 2929194, 5134925, 5162403, 3782017, 3820939, 2772524, 5091948,
    4862540, 4051532, 503377, 671313, 563557, 2936363, 2997865, 897313, 897409, 893321, 897633,
    898657, 2601577, 898433, 910894, 631241, 4863601, 899660, 696777, 5939660, 4922957, 2831953,
    935339, 3022413]
/-- Ordered certificate data `quadCut6r2x8_cuts_t19` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t19 : List Nat :=
  [303593, 636460, 5031304, 840236, 3573344, 6141548, 2823750]
/-- Ordered certificate data `quadCut6r2x8_cuts_t20` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t20 : List Nat :=
  [6134283, 1652235, 1947147, 6146571, 4835855, 5094960, 1947051, 4732429, 5884423, 1947179,
    2995760, 2799147, 2799115, 772457, 773611, 5883374, 2864681, 2803182, 2805230, 3846564,
    972196, 4021705, 1906125, 2869704, 5169741, 5127749, 3782151, 4011529, 4011534, 4901391,
    5065229, 2971149, 562637, 869837, 500003, 2864585, 2803179, 694795, 5066222, 432683, 706919,
    707047, 708071, 2704875, 707079, 708103, 775726, 705037, 891435, 6134320, 3952077, 4990541,
    966217, 3057229]
/-- Ordered certificate data `quadCut6r2x8_cuts_t21` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t21 : List Nat :=
  [236139, 636430, 4963850, 876046, 3769830, 5950991, 2895264]
/-- Ordered certificate data `quadCut6r2x8_cuts_t22` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t22 : List Nat :=
  [4792942, 564487, 3851752, 4967718, 4818406, 1672681, 876041, 641511, 1672806, 630375, 1903118,
    2703875, 2695791, 3743335, 3743344, 2804239, 760432, 3904042, 5066149, 500064, 5054983,
    875842]
/-- Ordered certificate data `quadCut6r2x8_cuts_t23` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_t23 : List Nat :=
  [6066736, 2954661, 1993131, 908646, 911718, 6098347, 2851376, 2297325, 956900, 689701, 265569]

private theorem ok_t0 : validCell 20 30 moves L2 L3 8 0 quadCut6r2x8_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 20 30 moves L2 L3 8 1 quadCut6r2x8_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 20 30 moves L2 L3 8 2 quadCut6r2x8_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 20 30 moves L2 L3 8 3 quadCut6r2x8_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 20 30 moves L2 L3 8 4 quadCut6r2x8_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 20 30 moves L2 L3 8 5 quadCut6r2x8_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 20 30 moves L2 L3 8 6 quadCut6r2x8_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 20 30 moves L2 L3 8 7 quadCut6r2x8_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 20 30 moves L2 L3 8 8 quadCut6r2x8_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 20 30 moves L2 L3 8 9 quadCut6r2x8_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 20 30 moves L2 L3 8 10 quadCut6r2x8_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 20 30 moves L2 L3 8 11 quadCut6r2x8_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 20 30 moves L2 L3 8 12 quadCut6r2x8_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 20 30 moves L2 L3 8 13 quadCut6r2x8_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 20 30 moves L2 L3 8 14 quadCut6r2x8_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 20 30 moves L2 L3 8 15 quadCut6r2x8_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 20 30 moves L2 L3 8 16 quadCut6r2x8_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 20 30 moves L2 L3 8 17 quadCut6r2x8_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 20 30 moves L2 L3 8 18 quadCut6r2x8_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 20 30 moves L2 L3 8 19 quadCut6r2x8_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 20 30 moves L2 L3 8 20 quadCut6r2x8_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 20 30 moves L2 L3 8 21 quadCut6r2x8_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 20 30 moves L2 L3 8 22 quadCut6r2x8_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 20 30 moves L2 L3 8 23 quadCut6r2x8_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r2x8_cuts_r2_x8` for the quad cut6r2x8 case. -/
noncomputable def quadCut6r2x8_cuts_r2_x8 : List (List Nat) :=
  [quadCut6r2x8_cuts_t0, quadCut6r2x8_cuts_t1, quadCut6r2x8_cuts_t2, quadCut6r2x8_cuts_t3,
    quadCut6r2x8_cuts_t4, quadCut6r2x8_cuts_t5, quadCut6r2x8_cuts_t6, quadCut6r2x8_cuts_t7,
    quadCut6r2x8_cuts_t8, quadCut6r2x8_cuts_t9,
    quadCut6r2x8_cuts_t10, quadCut6r2x8_cuts_t11, quadCut6r2x8_cuts_t12, quadCut6r2x8_cuts_t13,
      quadCut6r2x8_cuts_t14, quadCut6r2x8_cuts_t15, quadCut6r2x8_cuts_t16, quadCut6r2x8_cuts_t17,
      quadCut6r2x8_cuts_t18,
    quadCut6r2x8_cuts_t19, quadCut6r2x8_cuts_t20, quadCut6r2x8_cuts_t21, quadCut6r2x8_cuts_t22,
      quadCut6r2x8_cuts_t23]

theorem cut_r2_x8 : validRepRound 20 30 moves L2 L3 8 quadCut6r2x8_cuts_r2_x8 = true := by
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
