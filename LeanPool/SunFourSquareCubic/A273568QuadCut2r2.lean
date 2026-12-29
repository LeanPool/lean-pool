/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r2 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r2_cuts_r2_x0` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x0 : List (List Nat) :=
  [[], [699943, 699616, 664099], [673923], [], [], [], [], [2589959, 659907], [2496996, 625952],
    [], [], [], [], [707808], [634400, 598564, 598147], [], [], [], [], [], [], [302308, 299565],
    [327908, 331306], []]
theorem cut_r2_x0 : validRepRound 18 24 moves L2 L3 0 quadCut2r2_cuts_r2_x0 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x1` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x1 : List (List Nat) :=
  [[], [531879], [2865442, 397828, 459213], [], [], [2427267, 732708, 698859], [595431], [], [],
    [690436], [2397536, 599432, 565799], [], [], [2635201, 433481, 495111], [753988], [],
    [3581472, 336928, 336960], [764454, 633318], [534053, 664837], [336994, 336993, 3615267],
    [3581441, 472161, 472096], [431622, 432454], [461317, 460197], [472162, 472128, 3615234]]
theorem cut_r2_x1 : validRepRound 18 24 moves L2 L3 1 quadCut2r2_cuts_r2_x1 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x2` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x2 : List (List Nat) :=
  [[655715, 530914], [201062], [], [669120, 3580002], [462049, 604519], [], [601249, 363941], [],
    [3914945, 769220, 2635937, 2562502], [], [2862340, 334020, 3479681, 2458849], [], [], [267523,
    2531392], [562592, 754978], [775588], [759073], [724419], [2467040, 5774755, 1578403, 99746,
    5938402, 3841474], [], [2568355, 4916576, 1705312, 3870978, 606562, 4919458], [], [661985],
    [597248]]
theorem cut_r2_x2 : validRepRound 18 24 moves L2 L3 2 quadCut2r2_cuts_r2_x2 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x3` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x3 : List (List Nat) :=
  [[393603, 296297], [], [2494980, 1279457, 2770381, 675106], [], [], [2728416], [637410], [], [],
    [], [3818850, 1721632, 561442, 2834561], [5767460], [1448163], [], [], [1413216], [],
    [5982601, 5769573, 2427364, 5573097], [361766, 572706], [5441893], [], [], [], []]
theorem cut_r2_x3 : validRepRound 18 24 moves L2 L3 3 quadCut2r2_cuts_r2_x3 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x4` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x4 : List (List Nat) :=
  [[5741025, 296397, 3581389, 2698566, 5846342, 4629921], [503265, 4692449, 2635042, 531650,
    371014, 5780969], [470368], [3483173, 2696741, 2703909, 2296001, 3917255, 1820107, 2868578,
    2597354, 604718], [], [200967, 427429, 737829], [], [], [], [401793], [], [533666, 299557,
    763424], [1552640, 2668704, 1540257], [5541159], [300579, 1648160], [694791], [], [], [],
    [295439], [], [], [1617121, 394659], []]
theorem cut_r2_x4 : validRepRound 18 24 moves L2 L3 4 quadCut2r2_cuts_r2_x4 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x5` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x5 : List (List Nat) :=
  [[], [2799811, 666817, 2365857, 1417672, 3704065, 3840096], [366624, 2856992, 774176, 3802144],
    [], [], [198688, 2754592, 667680, 2725920], [2424994, 399520, 2768352, 1552746, 3771712,
    3801153], [], [1785029, 2801167], [464295], [], [1609061], [1315013, 2359853], [], [535015],
    [1609158], [502245], [], [329193], [], [467366], [637356], [], []]
theorem cut_r2_x5 : validRepRound 18 24 moves L2 L3 5 quadCut2r2_cuts_r2_x5 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x6` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x6 : List (List Nat) :=
  [[235783], [], [], [2363717, 594245, 2694469], [628204], [229836], [657737], [738632], [], [],
    [], [], [], [2798983, 691591, 2821511], [776645], [], [4882826], [4429356, 2765253, 360837,
    741605, 688516, 3887559, 2827788, 5538339, 740581, 636295, 707975], [3910051, 4489763], [],
    [5812736, 3643744], [], [5804426], [4936202, 2397447, 571719, 234725, 561478, 3380485,
    2498090, 4764160, 231653, 133445, 264517]]
theorem cut_r2_x6 : validRepRound 18 24 moves L2 L3 6 quadCut2r2_cuts_r2_x6 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x7` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x7 : List (List Nat) :=
  [[1752387, 1543491, 2755904, 470506, 470510, 2858476, 1682922, 2591209, 2591840], [660992,
    662880], [3717603, 2670051, 2563555, 1547747], [], [401795], [], [401764, 660999], [], [],
    [1616358, 1380839, 335335, 335329], [], [], [], [2327042, 3378690, 695757, 231840, 2563596,
    230787, 1279171], [202112, 2856320], [4424194, 762376, 497992], [692738, 692745], [],
    [1246601], [2635078, 539974, 231779, 495943, 497098], [2737699, 2460006, 637283, 2558443,
    4658667, 2558438, 658989, 560685, 3808611, 2559491], [196902], [2768003, 495085, 724490],
    [430637, 5901869, 2298279]]
theorem cut_r2_x7 : validRepRound 18 24 moves L2 L3 7 quadCut2r2_cuts_r2_x7 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x8` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x8 : List (List Nat) :=
  [[], [3481092, 1580548], [4796930], [427331, 2528576, 1480192, 99651], [369194], [666145,
    337345, 742728, 659916, 2794952, 703945, 2794945], [472588], [504065, 497153, 233932, 2494721,
    3543496, 332264, 693576], [2366918], [], [2831620], [], [4492834], [1712675, 532864, 2761091,
    606592], [], [3882534, 1771046], [262569, 531904, 1813700, 4901316, 769570, 2632802],
    [1574306, 2426274], [2800836, 701958], [], [2429124, 266788], [], [570859, 722179, 4328710,
    334338, 1513668, 2556992], [1574242, 2637154]]
theorem cut_r2_x8 : validRepRound 18 24 moves L2 L3 8 quadCut2r2_cuts_r2_x8 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x9` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x9 : List (List Nat) :=
  [[3617094, 3905830], [], [], [2559296, 567683], [5772843, 168420], [5840288, 3750304, 2727328,
    2734496, 630183, 459172, 2829828, 732356, 776388, 3878438, 3878448, 2623969, 2231682, 604608],
    [431268, 2527363], [534918, 1655174, 233964, 531948, 463340, 2636268, 540043, 1183212,
    2855395], [], [], [3413540, 4629028, 1213988, 2524708], [1812512, 627073], [], [], [2654624,
    688553], [739844, 134497, 723460], [], [594182], [3614121], [337191, 771464], [698660],
    [564640, 735648, 459213, 466348], [499139], [724353, 1656136]]
theorem cut_r2_x9 : validRepRound 18 24 moves L2 L3 9 quadCut2r2_cuts_r2_x9 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x10` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x10 : List (List Nat) :=
  [[], [202273], [1542595], [3507397], [639137], [], [1212579, 133572, 524451, 1720773, 1611113],
    [], [], [], [471595, 2805098], [], [362627, 2394406, 297156, 3672358, 533798, 1149348, 264389,
    1509667], [], [2535587, 734371, 502085], [5769510], [], [], [639329], [], [1723713, 1705284],
    [702892], [], [235585]]
theorem cut_r2_x10 : validRepRound 18 24 moves L2 L3 10 quadCut2r2_cuts_r2_x10 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r2_cuts_r2_x11` for the quad cut2r2 case. -/
noncomputable def quadCut2r2_cuts_r2_x11 : List (List Nat) :=
  [[], [2734304], [], [2569314, 2525632], [], [], [2426081], [2434146, 2860385], [], [], [331905],
    [], [], [735360], [], [], [], [], [1822185], [], [], [1115564], [], []]
theorem cut_r2_x11 : validRepRound 18 24 moves L2 L3 11 quadCut2r2_cuts_r2_x11 = true := by
  decide +kernel

end Sun273568.Quad.Prune2
