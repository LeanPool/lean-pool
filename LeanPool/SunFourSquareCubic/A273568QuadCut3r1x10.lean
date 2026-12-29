/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x10 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x10_cuts_t0` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t0 : List Nat :=
  [699780, 592388, 754176, 2888138, 606634, 537926, 201130, 806080, 2922915, 4830400, 1486368,
    201223, 301575, 868449]
/-- Ordered certificate data `quadCut3r1x10_cuts_t1` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t1 : List Nat :=
  [297223, 467399, 2565575, 761128, 2565574, 2332106, 267722, 1447370, 5707210, 467402, 2626753,
    566786, 6006023, 2918628, 2853127, 670151, 2827754, 2902146, 2832771, 461221, 470437, 461189,
    461228, 1781157, 735653, 765088, 437408, 4109792, 2698628, 2670624, 436322, 573920, 1451491,
    302607, 1655264, 607712, 435522, 770080, 2634945, 767040]
/-- Ordered certificate data `quadCut3r1x10_cuts_t2` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t2 : List Nat :=
  [300526, 2958830, 1549804, 2951655, 505226, 1952032, 2026784]
/-- Ordered certificate data `quadCut3r1x10_cuts_t3` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t3 : List Nat :=
  [2528814, 957896, 3052998, 2798115, 2634278, 728323, 635011, 1749123, 2798918, 3988003, 841824,
    842272, 2558507, 3869227, 2832939, 1784163, 1784355, 4917600, 3869216, 728419, 728360,
    3677475, 721257, 728425, 2818592, 724512, 2196000, 1650052, 2798854, 5780742, 2802216, 809058,
    705068]
/-- Ordered certificate data `quadCut3r1x10_cuts_t4` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t4 : List Nat :=
  [235649, 3680803, 602661, 700964, 2787686, 671138, 3738054, 4997607, 854534, 4014599, 803079,
    3344872, 3375201, 4430081, 433411, 2296289, 494049, 428520, 432616, 3408385, 1382888, 2533864,
    530689, 3414369, 3415425, 825832, 199011, 428387, 435555, 861731, 871521, 759141, 1913386,
    2596392, 269864, 500264, 836038, 2933955, 830726]
/-- Ordered certificate data `quadCut3r1x10_cuts_t5` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t5 : List Nat :=
  [3051842, 2728260, 2363720, 5878212, 930244, 2628801, 4014625, 926115, 942499, 795048, 3652107,
    2735527, 3642794, 3784107, 4013483, 5066155, 4017707, 4017709, 860587, 1920422, 1920550]
/-- Ordered certificate data `quadCut3r1x10_cuts_t6` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t6 : List Nat :=
  [3314021, 2008514, 561378, 961891, 904547, 1920427, 3001771, 1960363, 2756012, 1578504, 628139,
    857515, 900519, 867755, 857448, 857512, 890283, 5022188, 1892835, 595403, 32930, 5645634,
    1451494, 1955340, 789987, 3059776, 2535488, 3060800, 4763936, 595273, 570816, 834883]
/-- Ordered certificate data `quadCut3r1x10_cuts_t7` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t7 : List Nat :=
  [4021728, 908805, 729635, 2761128, 2761130, 100813, 461261, 2859555, 1941760, 465354, 673159,
    854246, 4015334, 2361897, 1540521, 493993, 769511, 395524, 925027, 3548706, 898571, 702856,
    1744396, 302371, 302499, 938370, 605446, 3974466, 593153, 4046086, 495112]
/-- Ordered certificate data `quadCut3r1x10_cuts_t8` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t8 : List Nat := [201058,2162912,657632,819463,3473935]
/-- Ordered certificate data `quadCut3r1x10_cuts_t9` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t9 : List Nat :=
  [963874, 963938, 898409, 963945, 978281, 1942987, 570658, 2005350, 432489, 891241, 2005353,
    669225, 830887, 724226, 1857928, 3980711, 801955]
/-- Ordered certificate data `quadCut3r1x10_cuts_t10` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t10 : List Nat :=
  [3075429, 3075461, 6221195, 965989, 978405, 978411, 4017504, 2427302, 333222, 961003, 337376,
    4063717, 230757]
/-- Ordered certificate data `quadCut3r1x10_cuts_t11` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t11 : List Nat :=
  [592300, 2497600, 599595, 3677346, 2662662, 466344, 892328, 4045224, 466348, 2563564, 466413,
    900587, 435756, 5545504, 834944, 821804, 3448320, 499200, 502283, 1351216, 828972, 820779,
    928271, 1973771, 299401, 3038760, 537922, 904683]
/-- Ordered certificate data `quadCut3r1x10_cuts_t12` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t12 : List Nat :=
  [596517, 960867, 2527554, 3814754, 3003754, 6213826, 1948138, 1954283, 5165417, 963842, 438600,
    976133, 2020707, 960803, 659618, 3804291, 3820675, 2765889, 2766017, 401667, 4628801, 4596040,
    2761059, 2395688, 2526760, 2532904, 2623879, 3869063, 724485, 4066435, 2395395, 3581190,
    2395683, 5678630, 6071490, 6075586, 839874, 3581186, 6071554, 832770, 6071558, 832774, 426531,
    658628, 3575046, 6075587, 832771, 1885638, 557513, 3810658, 5154146, 665058, 4457963, 296427,
    1738083, 4457961, 1934825, 2990569, 1246691, 3075625, 2162980, 2983205, 3705350, 2990373,
    2990565, 1934821, 1279465, 4038121, 2366949, 3775844, 1584672, 1586720, 3067397, 3055109,
    4105378, 5088810, 5172779, 2990441, 3075433, 1934827, 4039147, 5088811, 2366625, 2366945,
    4038113, 4039137, 5611013, 4038945, 896357, 2723330, 4038817, 951488]
/-- Ordered certificate data `quadCut3r1x10_cuts_t13` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t13 : List Nat :=
  [435623, 832973, 696580, 2797830, 3060072, 3069288, 3002722, 978274, 3003748, 1717603, 708963,
    969065, 975275, 2901219, 232974, 1215843, 2698468, 772324, 2869508, 772359, 1908964, 2690571,
    1888706, 823625, 903560, 233826, 796200, 666976, 1708320, 430400, 201120]
/-- Ordered certificate data `quadCut3r1x10_cuts_t14` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t14 : List Nat :=
  [674979, 4116578, 823554, 708994, 3073186, 6148450, 978274, 864611, 4116930, 1718731, 905571,
    2760067, 1706370, 2993348, 761060, 3513473, 526560, 3375395, 527554, 3973448, 1883562,
    1883594, 5029325, 426275, 1883457, 433443, 1941994, 4047338, 532867, 532963, 264611]
/-- Ordered certificate data `quadCut3r1x10_cuts_t15` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t15 : List Nat :=
  [663906, 958818, 668006, 6213826, 3842306, 269633, 264546, 6213990, 3547498, 3809642, 671110,
    674182, 2793864, 1646986, 3809674, 2361739, 2761099, 674150, 1919494, 2694630, 663014,
    2771430, 674283, 674153, 2798850, 2630017, 4896136, 766378, 5512577, 669062, 537992, 704904,
    701986, 701992, 1482118, 4427045, 723168, 1149217, 593057, 2526466, 2798914, 1351180, 1477826,
    3575046, 2797896, 1619138, 396546, 2535682, 561666, 537990, 925185, 701830, 705990, 841158,
    2231810, 1889806, 705730, 2797826, 2803138, 2962950, 1877474, 2461190, 920641, 696769, 696814,
    1886702, 3023265, 691654, 2793926, 1745382]
/-- Ordered certificate data `quadCut3r1x10_cuts_t16` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t16 : List Nat :=
  [634280, 672264, 2591208, 895428, 902596, 1951177, 1483209, 4039113, 5092809, 1820105, 334276,
    2900488, 2359789]
/-- Ordered certificate data `quadCut3r1x10_cuts_t17` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t17 : List Nat :=
  [2006274, 572679, 4936960, 601512, 595304, 470437, 2895269]
/-- Ordered certificate data `quadCut3r1x10_cuts_t18` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t18 : List Nat :=
  [2828839, 2769288, 3675528, 660908, 1855880, 639496, 803208, 802184, 534948, 774564, 364036,
    333357, 564775, 794159, 2924079, 2760042, 807466, 2561544, 267824, 867779, 1883683, 1575432,
    804161, 4073920]
/-- Ordered certificate data `quadCut3r1x10_cuts_t19` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t19 : List Nat :=
  [741802, 263590, 672168, 492006, 524780, 4654304, 2603488, 4800833, 3052768, 3052576, 2004193,
    2017377, 606563, 606531, 5772609, 2692423, 535907, 842115, 2689281]
/-- Ordered certificate data `quadCut3r1x10_cuts_t20` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t20 : List Nat :=
  [1385633, 2663586, 3804355, 264385, 2789734, 266699, 493665, 858596, 198116, 853476, 911783,
    1943050, 1612065]
/-- Ordered certificate data `quadCut3r1x10_cuts_t21` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t21 : List Nat :=
  [5538252, 796039, 2731492, 369892, 839072, 296457, 1779209, 4886917, 2982348, 397700, 2941356,
    2938019, 909772, 2535786]
/-- Ordered certificate data `quadCut3r1x10_cuts_t22` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t22 : List Nat :=
  [3244162, 3604610, 1515650, 2826466, 726146, 506411, 1620513, 693410, 2937221, 2916747, 960835,
    1543431, 1936647, 98856, 885288, 1215618, 2362498, 626116, 1147332, 1507780, 5770788, 2197792,
    2821408, 2769444, 2362496, 5939492, 464000, 4864128, 2654765, 2770477, 1945828, 3801512,
    1707560, 902567, 2362656, 533001, 737840, 2892039, 3954951, 809448, 368900, 2894152, 397792,
    5911014, 2660897, 5642657, 1943013, 894378, 402917, 897509, 393633]
/-- Ordered certificate data `quadCut3r1x10_cuts_t23` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_t23 : List Nat :=
  [5505382, 2760901, 3031490, 3641706, 595427, 1654250, 4868586, 2923848, 1883626, 671179, 831815,
    295364, 697636, 894340, 557376, 1517699, 300161, 4826529, 533633, 1576225, 4489604, 1933700,
    2988515, 1949194, 502287, 5089807, 5833193, 1933801, 2425359, 1842464, 4037920, 3006752,
    229897, 1933833, 1941001, 2982415, 335375, 5018080, 3007977, 4056352, 335408, 1383936,
    2918663, 2328839, 3672290, 822499, 531845, 636429, 605673, 839905, 661767, 2523649, 3814913,
    429319, 605672, 3814919, 1147105, 655585, 429313, 426503, 898567]

private theorem ok_t0 : validCell 18 30 moves L1 L2 10 0 quadCut3r1x10_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 10 1 quadCut3r1x10_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 10 2 quadCut3r1x10_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 10 3 quadCut3r1x10_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 10 4 quadCut3r1x10_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 10 5 quadCut3r1x10_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 10 6 quadCut3r1x10_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 10 7 quadCut3r1x10_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 10 8 quadCut3r1x10_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 10 9 quadCut3r1x10_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 10 10 quadCut3r1x10_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 10 11 quadCut3r1x10_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 10 12 quadCut3r1x10_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 10 13 quadCut3r1x10_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 10 14 quadCut3r1x10_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 10 15 quadCut3r1x10_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 10 16 quadCut3r1x10_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 10 17 quadCut3r1x10_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 10 18 quadCut3r1x10_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 10 19 quadCut3r1x10_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 10 20 quadCut3r1x10_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 10 21 quadCut3r1x10_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 10 22 quadCut3r1x10_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 10 23 quadCut3r1x10_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x10_cuts_r1_x10` for the quad cut3r1x10 case. -/
noncomputable def quadCut3r1x10_cuts_r1_x10 : List (List Nat) :=
  [quadCut3r1x10_cuts_t0, quadCut3r1x10_cuts_t1, quadCut3r1x10_cuts_t2, quadCut3r1x10_cuts_t3,
    quadCut3r1x10_cuts_t4, quadCut3r1x10_cuts_t5, quadCut3r1x10_cuts_t6, quadCut3r1x10_cuts_t7,
    quadCut3r1x10_cuts_t8, quadCut3r1x10_cuts_t9,
    quadCut3r1x10_cuts_t10, quadCut3r1x10_cuts_t11, quadCut3r1x10_cuts_t12,
      quadCut3r1x10_cuts_t13, quadCut3r1x10_cuts_t14, quadCut3r1x10_cuts_t15,
      quadCut3r1x10_cuts_t16, quadCut3r1x10_cuts_t17, quadCut3r1x10_cuts_t18,
    quadCut3r1x10_cuts_t19, quadCut3r1x10_cuts_t20, quadCut3r1x10_cuts_t21,
      quadCut3r1x10_cuts_t22, quadCut3r1x10_cuts_t23]

theorem cut_r1_x10 : validRepRound 18 30 moves L1 L2 10 quadCut3r1x10_cuts_r1_x10 = true := by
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
