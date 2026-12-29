/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x8 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x8_cuts_t0` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t0 : List Nat :=
  [3675657, 2623782, 823816, 526629, 2021665, 731424, 856456, 438664, 3576168, 561547, 561544,
    5812616, 730606, 2906606, 3547496, 3584360, 2859400, 266569, 168489, 1480226, 836871]
/-- Ordered certificate data `quadCut3r1x8_cuts_t1` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t1 : List Nat :=
  [3718690, 506403, 933411, 628225, 639495, 3053057, 493894, 2920840, 1722697, 3641704, 2591078,
    3027267, 602435, 265675, 395616, 887142, 696777]
/-- Ordered certificate data `quadCut3r1x8_cuts_t2` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t2 : List Nat :=
  [1850757, 3880486, 427567, 2026690, 5172642, 2026918, 2760994, 671013]
/-- Ordered certificate data `quadCut3r1x8_cuts_t3` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t3 : List Nat :=
  [460224, 670150, 3058817, 3718624, 572901, 566761, 2659617, 2597984, 266533, 3445856, 568449,
    1451492, 569828, 565728, 495043, 499840, 572544, 363649, 560257, 822401, 1879169, 836737,
    2670052, 566757, 565280, 668992, 6010176, 668132, 438762, 668138, 669162, 799210, 3610124,
    794917, 788005, 132259, 3770696, 2885960, 1822024, 2907464, 1815944, 2492675, 2722115,
    5033155, 2885958]
/-- Ordered certificate data `quadCut3r1x8_cuts_t4` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t4 : List Nat :=
  [2822696, 960741, 929160, 733442, 895495, 436743, 5092871, 1891621, 1993760, 919809, 2936104,
    941377, 2936137, 675144, 762272, 1822144, 798816, 6010336, 434665, 1879333, 4530592, 663968,
    764320, 2870688, 1823136, 764352, 872544, 1681856, 774240, 3068321, 940522, 871681, 773441,
    2427137, 3025153, 6161924, 907786, 4042053, 472420, 803332, 2736482, 2635108, 429475, 461315,
    4100353, 954881, 600160, 665696, 2771040, 3805441, 3811808, 3811811, 3058147, 970849, 968239,
    960803, 961001, 2533664, 436704, 436713, 2664931, 4630824, 1684808, 931144]
/-- Ordered certificate data `quadCut3r1x8_cuts_t5` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t5 : List Nat :=
  [673184, 5809440, 3708993, 201954, 2297059, 2594913, 2595041, 907552, 1983585, 867683, 933219,
    3041635, 571681, 426441, 1981537, 933217, 497729, 933089, 2594018, 497890, 559393, 803342,
    775714, 3880430, 701934, 2940293, 701897, 701925, 2905543, 1740261, 2130280, 625825, 838952,
    624929, 6187457, 776677, 701888, 2831845, 435657, 2856325, 5931463, 2840007, 742958, 2523529,
    852416, 871809]
/-- Ordered certificate data `quadCut3r1x8_cuts_t6` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t6 : List Nat :=
  [627237, 692773, 4902437, 921829, 805314, 955850, 2894350, 1807847, 6081827, 739424, 629225,
    1881347, 825699, 865740, 2864620, 2020449, 976257, 952769, 2864622, 1891815, 975241, 669121,
    832897, 2230721, 3051969, 6194726, 808492, 3839367, 823555, 5443939, 823651, 858467, 2930019,
    1926499, 872544, 1478915, 877664, 3041633, 735782, 639398, 526880, 622944, 2569634, 2734502,
    4073921, 928289, 1684940, 970188, 4821486, 944160, 856160, 4002080, 3019040, 4002083, 4008385,
    933385, 922080, 922089, 397408, 4010080, 2593056, 626979, 2724323, 627177]
/-- Ordered certificate data `quadCut3r1x8_cuts_t7` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t7 : List Nat :=
  [494049, 3711008, 2014240, 2016288, 3645505, 565313, 2662561, 967841, 368802, 565410, 2665634,
    968096, 968097, 673184, 3068320, 626152, 540129, 5742051, 808419, 2359456, 867683, 735784,
    910850, 426209, 6213889, 428513, 767470, 3004677, 3245517, 1933607, 904487, 3951912, 904488,
    2940231, 904680, 668993, 6130949, 658691, 3006725, 2927943, 909832, 904451, 2903335, 844071,
    630248, 2723306]
/-- Ordered certificate data `quadCut3r1x8_cuts_t8` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t8 : List Nat :=
  [955682, 670752, 1115659, 1246734, 702947, 1980899, 3036643, 972303, 1612289]
/-- Ordered certificate data `quadCut3r1x8_cuts_t9` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t9 : List Nat := [1414688,531880,573826]
/-- Ordered certificate data `quadCut3r1x8_cuts_t10` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t10 : List Nat :=
  [929250, 869473, 1115693, 1312296, 901408, 2015520, 3075360, 1548833, 945705]
/-- Ordered certificate data `quadCut3r1x8_cuts_t11` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t11 : List Nat := [1414659,506178,468427]
/-- Ordered certificate data `quadCut3r1x8_cuts_t12` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t12 : List Nat :=
  [1787207, 1987714, 624137, 5133666, 1987940, 3952132, 869863, 2955746]
/-- Ordered certificate data `quadCut3r1x8_cuts_t13` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t13 : List Nat :=
  [525571, 868612, 334311, 2600417, 3710048, 497761, 557312, 164033, 491713, 753857, 496833,
    1807553, 769217, 563395, 572611, 497955, 3718435, 2669862, 498983, 499177, 2464864, 605478,
    1645862, 3019969, 572711, 727527, 722439, 328928, 870694, 6081923, 871811, 641417, 870793,
    871817, 739721, 3681834, 1881548, 3987916, 1887690, 2525644, 3869132, 2820484, 4961408,
    2525568, 2689472]
/-- Ordered certificate data `quadCut3r1x8_cuts_t14` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t14 : List Nat :=
  [3616303, 1991137, 461287, 764462, 2558436, 666058, 641482, 2730445, 502186, 502218, 4799946,
    793896, 2906408, 791011, 2738637, 2693581, 769477, 2922954, 334316, 371215, 1682946]
/-- Ordered certificate data `quadCut3r1x8_cuts_t15` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t15 : List Nat :=
  [3718658, 573952, 968192, 559492, 2861514, 2664909, 1913324, 2656676, 3066240, 602496, 437793,
    472613, 3026465, 690596, 592291, 197032, 891368]
/-- Ordered certificate data `quadCut3r1x8_cuts_t16` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t16 : List Nat :=
  [2769419, 606603, 526860, 657932, 934283, 4082059, 5080583, 2626054, 525835, 503873, 872896,
    368036, 6129197, 857540, 1310850, 1738189, 99789, 6153699, 268834, 1955309, 1740269, 2955586,
    3021122, 1993026, 2533738, 3547528, 869703, 825671, 661730]
/-- Ordered certificate data `quadCut3r1x8_cuts_t17` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t17 : List Nat :=
  [859564, 761260, 1823148, 889159, 268615, 893255, 397703, 429220, 3880196, 827882, 426536,
    822731, 1959371, 3023393, 2531882, 1481029, 3050987]
/-- Ordered certificate data `quadCut3r1x8_cuts_t18` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t18 : List Nat :=
  [602540, 3607047, 3607052, 791054, 395656, 1509768, 471432, 2558472, 2963982, 395658, 602507,
    397835, 1485952, 893058, 910818, 969257, 335366, 861732, 859686, 4114992, 977088, 1682852,
    2006179, 3074608, 870925, 870960, 635403, 6212962, 6142310, 1686955, 3984642, 906500, 3001704,
    904322, 3001700, 928800, 601312, 601313, 2464995, 597219]
/-- Ordered certificate data `quadCut3r1x8_cuts_t19` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t19 : List Nat := [32961,2919877,830692]
/-- Ordered certificate data `quadCut3r1x8_cuts_t20` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t20 : List Nat :=
  [1676483, 600621, 602538, 731688, 592266, 1575370, 592330, 606666, 3672613, 2769448, 3672618,
    2624046, 602474, 694466, 775458, 1480038, 1975520, 930319, 665092, 663046, 299556, 3027504,
    938115, 603693, 668203, 668208, 4084272, 1619371, 5947812, 6174114, 2799014, 701634, 906694,
    3913154, 3847629, 955489, 398499, 2397344, 402592, 398497]
/-- Ordered certificate data `quadCut3r1x8_cuts_t21` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t21 : List Nat := [99457,758981,2851079]
/-- Ordered certificate data `quadCut3r1x8_cuts_t22` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t22 : List Nat :=
  [471466, 3060138, 965034, 2566692, 4884005, 461354, 854570, 460333, 2964013, 300390, 5932555,
    607297, 872707, 666886, 33128, 268802, 4969760, 1933673, 1955177, 1934696, 1248450, 2693578,
    2019714, 2724268, 2761090, 3056002, 762245, 860322, 671109]
/-- Ordered certificate data `quadCut3r1x8_cuts_t23` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_t23 : List Nat :=
  [600389, 268677, 694661, 698757, 664938, 828778, 1926506, 2726412, 1679751, 622822, 754088,
    1824168, 3054081, 626190, 760201, 3952070, 4063657]

private theorem ok_t0 : validCell 18 30 moves L1 L2 8 0 quadCut3r1x8_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 8 1 quadCut3r1x8_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 8 2 quadCut3r1x8_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 8 3 quadCut3r1x8_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 8 4 quadCut3r1x8_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 8 5 quadCut3r1x8_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 8 6 quadCut3r1x8_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 8 7 quadCut3r1x8_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 8 8 quadCut3r1x8_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 8 9 quadCut3r1x8_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 8 10 quadCut3r1x8_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 8 11 quadCut3r1x8_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 8 12 quadCut3r1x8_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 8 13 quadCut3r1x8_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 8 14 quadCut3r1x8_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 8 15 quadCut3r1x8_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 8 16 quadCut3r1x8_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 8 17 quadCut3r1x8_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 8 18 quadCut3r1x8_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 8 19 quadCut3r1x8_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 8 20 quadCut3r1x8_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 8 21 quadCut3r1x8_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 8 22 quadCut3r1x8_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 8 23 quadCut3r1x8_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x8_cuts_r1_x8` for the quad cut3r1x8 case. -/
noncomputable def quadCut3r1x8_cuts_r1_x8 : List (List Nat) :=
  [quadCut3r1x8_cuts_t0, quadCut3r1x8_cuts_t1, quadCut3r1x8_cuts_t2, quadCut3r1x8_cuts_t3,
    quadCut3r1x8_cuts_t4, quadCut3r1x8_cuts_t5, quadCut3r1x8_cuts_t6, quadCut3r1x8_cuts_t7,
    quadCut3r1x8_cuts_t8, quadCut3r1x8_cuts_t9,
    quadCut3r1x8_cuts_t10, quadCut3r1x8_cuts_t11, quadCut3r1x8_cuts_t12, quadCut3r1x8_cuts_t13,
      quadCut3r1x8_cuts_t14, quadCut3r1x8_cuts_t15, quadCut3r1x8_cuts_t16, quadCut3r1x8_cuts_t17,
      quadCut3r1x8_cuts_t18,
    quadCut3r1x8_cuts_t19, quadCut3r1x8_cuts_t20, quadCut3r1x8_cuts_t21, quadCut3r1x8_cuts_t22,
      quadCut3r1x8_cuts_t23]

theorem cut_r1_x8 : validRepRound 18 30 moves L1 L2 8 quadCut3r1x8_cuts_r1_x8 = true := by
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
