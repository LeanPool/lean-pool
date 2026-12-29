/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x1 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x1_cuts_t0` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t0 : List Nat :=
  [861574, 3774822, 2365897, 2398665, 2824649, 2400713, 3876297, 2400809, 3449390, 1841646,
    729376, 2833728, 434625, 2398702, 730606, 4994506, 2821248, 658788, 6147433, 3951909, 1953125,
    2998633, 4050379, 3449120, 730406, 729379, 265664, 729539, 265673, 2395593, 3870153, 1890633]
/-- Ordered certificate data `quadCut3r1x1_cuts_t1` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t1 : List Nat :=
  [858372, 2957608, 829699, 2597358, 788769, 2755105, 2763296, 3549696, 404768, 799273, 5573001,
    1317217, 2426977, 2623873, 1780041, 2894217, 2897452, 788873, 794153, 786721, 6031745,
    3839457, 962656, 953835, 3279366, 4100623]
/-- Ordered certificate data `quadCut3r1x1_cuts_t2` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t2 : List Nat := [131396,754026,1541248,3277153,870892]
/-- Ordered certificate data `quadCut3r1x1_cuts_t3` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t3 : List Nat :=
  [2899431, 601571, 471427, 604643, 394531, 930185, 3947749, 605414, 3948005, 2971169, 4085090,
    939170, 1278240, 368005]
/-- Ordered certificate data `quadCut3r1x1_cuts_t4` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t4 : List Nat :=
  [765221, 3314059, 2462091, 2757003, 3511691, 2764171, 3511819, 2463244, 2771201, 529760, 660865,
    2462123, 667051, 1741227, 4899176, 3707333, 2754689, 723396, 3511681, 667013, 166241, 660834,
    660866, 166283, 2460043, 2754955, 1954184, 6079948, 3851654, 1885638, 2930124, 2934219]
/-- Ordered certificate data `quadCut3r1x1_cuts_t5` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t5 : List Nat := [197892,853448,1638529,3343808,769449]
/-- Ordered certificate data `quadCut3r1x1_cuts_t6` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t6 : List Nat :=
  [758084, 2856330, 892226, 2692523, 691584, 2821632, 2825729, 3612193, 468353, 702988, 5475721,
    1216960, 2802185, 1711496, 3841417, 689536, 691593, 698892, 5934368, 3940768, 2329664, 931905,
    920013, 3345957, 4069933, 2526496]
/-- Ordered certificate data `quadCut3r1x1_cuts_t7` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t7 : List Nat :=
  [2804135, 501154, 471330, 504226, 459138, 965001, 605413, 3852518, 3852710, 2907648, 4121027,
    1377665, 975043, 337190]
/-- Ordered certificate data `quadCut3r1x1_cuts_t8` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t8 : List Nat :=
  [2962756, 530753, 639297, 640449, 560481, 968139, 537796, 2962596, 4011333, 202181, 973984,
    4119840, 1214818, 2907651]
/-- Ordered certificate data `quadCut3r1x1_cuts_t9` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t9 : List Nat :=
  [852323, 2916867, 2925058, 3711522, 563554, 869899, 5505483, 1419555, 798119, 2894251, 663969,
    2533770, 852427, 2957771, 857611, 2965006, 6095299, 854371, 1941995, 4073002, 918857, 3441190,
    934977, 3407969, 3906883, 2687427]
/-- Ordered certificate data `quadCut3r1x1_cuts_t10` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t10 : List Nat := [297447,690665,3442979,1477858,803274]
/-- Ordered certificate data `quadCut3r1x1_cuts_t11` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t11 : List Nat :=
  [2983138, 820519, 790982, 2429323, 2462091, 4034955, 2468235, 2993547, 2429451, 3478028, 895330,
    502147, 2462090, 889226, 2995682, 1912202, 5062124, 3616038, 1954283, 889190, 2229643, 329099,
    4031883, 895329, 895361, 329090, 3477858, 3885417, 3881353, 5978473, 1784101, 4012389]
/-- Ordered certificate data `quadCut3r1x1_cuts_t12` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t12 : List Nat :=
  [2867460, 430336, 570624, 640352, 625088, 937419, 537764, 2867396, 3916038, 266598, 944321,
    4090241, 1314243, 2971170]
/-- Ordered certificate data `quadCut3r1x1_cuts_t13` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t13 : List Nat := [363943,789932,1575139,3509634,701800]
/-- Ordered certificate data `quadCut3r1x1_cuts_t14` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t14 : List Nat :=
  [755138, 2983458, 2987555, 3773955, 627139, 773678, 5408203, 1351042, 697831, 2792942, 726496,
    2628904, 2590050, 3310656, 755147, 3904971, 2869803, 762414, 5997922, 757186, 1873357, 950664,
    3507717, 4107784, 4008194, 969824]
/-- Ordered certificate data `quadCut3r1x1_cuts_t15` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t15 : List Nat :=
  [2916579, 885127, 694629, 3548549, 3381705, 2398665, 2922953, 3448265, 2926025, 3381801,
    2333230, 1811752, 597282, 2398504, 825640, 2933155, 826819, 4966825, 2765193, 3816908,
    1716614, 3912134, 5910988, 1890765, 825797, 3381699, 2294217, 229833, 2916809, 826656, 229667,
    826816]
/-- Ordered certificate data `quadCut3r1x1_cuts_t16` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t16 : List Nat :=
  [370217, 730665, 1812011, 1756585, 3640448, 736384, 4040168, 908808, 5544417, 1513953, 1933542,
    905642, 2936258, 1933798, 2294241, 295393, 328161, 1871074, 895173, 1888674, 821670, 2918818,
    166310, 3076488, 3002888, 978472, 2953610, 2467173, 402889, 5068171]
/-- Ordered certificate data `quadCut3r1x1_cuts_t17` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t17 : List Nat :=
  [1182090, 2527523, 762149, 1317285, 4858281, 2398668, 861578, 604513, 1554689, 894440, 1615339,
    5711329, 468456, 5708161, 2398689, 924129, 927201, 894215, 2008327, 963079, 900352, 3053960,
    301544, 2991527, 959976, 295471, 911821, 1809801, 690722, 3772975, 368070, 368073]
/-- Ordered certificate data `quadCut3r1x1_cuts_t18` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t18 : List Nat :=
  [1350982, 794054, 5086666, 3447145, 694699, 1410475, 2698688, 3057131, 2758980, 301544, 661988,
    2005476, 563688, 956904, 661992, 672227, 2398466, 5806338, 923906, 926978, 5809506, 970244,
    1622498, 1513864, 570754, 1843659, 200232, 708937, 266697, 266533, 3550760, 853537]
/-- Ordered certificate data `quadCut3r1x1_cuts_t19` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t19 : List Nat :=
  [3670243, 835811, 1841708, 201262, 825902, 1913290, 3002895, 4125163, 807439, 971311, 1707172,
    2819393, 329029, 722245, 660677, 1956161, 1769601, 199938, 167170, 2395394, 4495618, 1615106,
    1707269, 2830625, 905642, 2759144, 5068171, 3845547, 2298246, 629193]
/-- Ordered certificate data `quadCut3r1x1_cuts_t20` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t20 : List Nat :=
  [370188, 667148, 1912334, 1852908, 3737729, 673921, 2857256, 470411, 2467270, 5004745, 3976618,
    878122, 5607840, 1446304, 2229664, 230816, 361888, 1869029, 2999651, 1869221, 842216, 4125001,
    943626, 2939434, 1935587, 826565, 1956323, 888293, 2985443, 265701]
/-- Ordered certificate data `quadCut3r1x1_cuts_t21` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t21 : List Nat :=
  [1419525, 698725, 5024104, 3510732, 791022, 1343982, 2598241, 202123, 202118, 3614218, 754176,
    3026381, 364970, 2822404, 725412, 1970596, 627114, 922026, 734626, 725418, 5869891, 954691,
    1684899, 2462019, 961859, 5877187, 1446217, 639267, 935460, 1742283, 133642, 809352]
/-- Ordered certificate data `quadCut3r1x1_cuts_t22` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t22 : List Nat :=
  [1248552, 2627970, 857478, 1216998, 4920812, 2462057, 765224, 790019, 3709453, 337253, 337291,
    504256, 1651008, 830890, 1682893, 5647776, 404906, 961952, 5640480, 2462112, 954784, 830791,
    1977671, 932391, 3019081, 837953, 364970, 929194, 2928103, 361997, 1911177, 843243]
/-- Ordered certificate data `quadCut3r1x1_cuts_t23` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_t23 : List Nat :=
  [3572962, 898274, 1741321, 201227, 889355, 1816936, 5004745, 2298149, 561547, 3941870, 2939437,
    3076557, 940557, 742957, 1705088, 133443, 1771716, 2752768, 229638, 655622, 729285, 1888512,
    2822570, 4559171, 1682755, 264515, 2459971, 1771846, 2767232, 842216]

private theorem ok_t0 : validCell 18 30 moves L1 L2 1 0 quadCut3r1x1_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 1 1 quadCut3r1x1_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 1 2 quadCut3r1x1_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 1 3 quadCut3r1x1_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 1 4 quadCut3r1x1_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 1 5 quadCut3r1x1_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 1 6 quadCut3r1x1_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 1 7 quadCut3r1x1_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 1 8 quadCut3r1x1_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 1 9 quadCut3r1x1_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 1 10 quadCut3r1x1_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 1 11 quadCut3r1x1_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 1 12 quadCut3r1x1_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 1 13 quadCut3r1x1_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 1 14 quadCut3r1x1_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 1 15 quadCut3r1x1_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 1 16 quadCut3r1x1_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 1 17 quadCut3r1x1_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 1 18 quadCut3r1x1_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 1 19 quadCut3r1x1_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 1 20 quadCut3r1x1_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 1 21 quadCut3r1x1_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 1 22 quadCut3r1x1_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 1 23 quadCut3r1x1_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x1_cuts_r1_x1` for the quad cut3r1x1 case. -/
noncomputable def quadCut3r1x1_cuts_r1_x1 : List (List Nat) :=
  [quadCut3r1x1_cuts_t0, quadCut3r1x1_cuts_t1, quadCut3r1x1_cuts_t2, quadCut3r1x1_cuts_t3,
    quadCut3r1x1_cuts_t4, quadCut3r1x1_cuts_t5, quadCut3r1x1_cuts_t6, quadCut3r1x1_cuts_t7,
    quadCut3r1x1_cuts_t8, quadCut3r1x1_cuts_t9,
    quadCut3r1x1_cuts_t10, quadCut3r1x1_cuts_t11, quadCut3r1x1_cuts_t12, quadCut3r1x1_cuts_t13,
      quadCut3r1x1_cuts_t14, quadCut3r1x1_cuts_t15, quadCut3r1x1_cuts_t16, quadCut3r1x1_cuts_t17,
      quadCut3r1x1_cuts_t18,
    quadCut3r1x1_cuts_t19, quadCut3r1x1_cuts_t20, quadCut3r1x1_cuts_t21, quadCut3r1x1_cuts_t22,
      quadCut3r1x1_cuts_t23]

theorem cut_r1_x1 : validRepRound 18 30 moves L1 L2 1 quadCut3r1x1_cuts_r1_x1 = true := by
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
