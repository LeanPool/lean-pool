/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r2 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r2_cuts_r2_x0` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x0 : List (List Nat) :=
  [[], [268385], [], [656744], [738433, 669159, 1947111], [801325], [], [], [], [], [771626],
    [833762, 903428, 1722628], [887276], [], [302144], [], [], [], [], [], [873922], [66656],
    [66656], [873761]]
theorem cut_r2_x0 : validRepRound 18 30 moves L2 L3 0 quadCut3r2_cuts_r2_x0 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x1` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x1 : List (List Nat) :=
  [[729545, 658560, 639337], [], [], [], [660875, 723073, 570828], [], [], [], [], [], [],
    [820450, 895371, 604521], [], [], [], [884963, 826825, 504268], [1953093], [198017], [297314],
    [1716646], [1885446], [363971], [131360], [1784293]]
theorem cut_r2_x1 : validRepRound 18 30 moves L2 L3 1 quadCut3r2_cuts_r2_x1 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x2` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x2 : List (List Nat) :=
  [[656869, 369134, 496036], [854467, 741828], [909799], [], [667944, 3903905], [1977824],
    [870894, 3975521], [2004259], [671206, 4049217], [2331971, 2561347], [869668, 3846529],
    [2467200, 2633088], [742693], [], [853287, 202024, 567654], [657664, 876806], [133579],
    [2862376, 3978502, 2907399, 1810823], [394785, 2732416], [200168, 868515, 1856995, 2622976],
    [591361, 2700611], [262601, 669920, 1956128, 2557475], [330152], [2921966, 3919300, 2939333,
    1874245]]
theorem cut_r2_x2 : validRepRound 18 30 moves L2 L3 2 quadCut3r2_cuts_r2_x2 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x3` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x3 : List (List Nat) :=
  [[603624], [464290, 464291], [], [1713697, 1713505], [], [269795], [3446308, 893356, 5066882,
    673122, 5048451, 2960514, 872802, 896420], [], [], [], [3511426, 5608738, 2463012, 2462785,
    2462849, 2463009, 797988, 2261315, 1551911], [], [], [], [], [1417608, 954464], [2967683],
    [635264], [3582177, 2566433, 3478817], [922720, 2623915, 2802220], [], [401957, 867887], [],
    []]
theorem cut_r2_x3 : validRepRound 18 30 moves L2 L3 3 quadCut3r2_cuts_r2_x3 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x4` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x4 : List (List Nat) :=
  [[911841, 1960427, 859617], [892385, 869921, 859681, 761391], [], [726241, 726503, 300519], [],
    [], [], [700870, 906594], [], [], [], [2789932, 2396584, 2729384, 627176, 725312, 626944,
    295336, 4030888, 2663848, 2999720, 4034984, 3001768, 629923], [1952101], [], [3934699,
    2897223], [], [5980322], [740480], [], [], [826786, 491975], [371073], [494949, 2992608], []]
theorem cut_r2_x4 : validRepRound 18 30 moves L2 L3 4 quadCut3r2_cuts_r2_x4 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x5` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x5 : List (List Nat) :=
  [[], [3545185, 399809, 2496963, 858566, 1907139], [], [706946], [], [], [3608640, 463200,
    2560354, 758117, 1806690], [802083], [234626, 234946, 234948], [], [], [2523522, 895168,
    904384], [336003, 336227, 336228], [], [], [2622755, 826529, 836769], [], [], [2721129], [],
    [], [2654668], [], []]
theorem cut_r2_x5 : validRepRound 18 30 moves L2 L3 5 quadCut3r2_cuts_r2_x5 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x6` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x6 : List (List Nat) :=
  [[2939298, 1611239], [], [], [], [], [], [], [], [], [4926561, 335106], [], [4985888, 299458],
    [], [], [2907490, 1551653], [], [], [1673667, 4032963, 4032972], [855464], [], [655819], [],
    [], [1476864, 3836160, 2787656]]
theorem cut_r2_x6 : validRepRound 18 30 moves L2 L3 6 quadCut3r2_cuts_r2_x6 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x7` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x7 : List (List Nat) :=
  [[2294848, 2295264, 891202], [268385], [], [1884680, 2933192], [2264517, 2265443, 134307,
    2265475, 3746217, 604613, 3746208, 2566605, 2735367], [], [4897248, 789866], [], [570530], [],
    [3816710], [], [], [458977, 2397634, 742894, 470528, 2930915, 730440, 2856166, 737608],
    [2501892, 656768], [501230, 2768366, 1709577], [2982402, 2982082, 1442050, 2827823, 1680641,
    3876330, 2919876], [4801634, 196999], [741664, 2331115], [1936865], [3808451, 2760102], [],
    [833057, 832939, 833067], []]
theorem cut_r2_x7 : validRepRound 18 30 moves L2 L3 7 quadCut3r2_cuts_r2_x7 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x8` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x8 : List (List Nat) :=
  [[3674633, 3543432], [], [], [1545312, 533600, 790821], [832841, 438560, 633248, 403744,
    666016], [563297, 2818503], [641507, 773612, 430435, 594403, 856419], [499744, 2886917], [],
    [], [], [], [], [1616992, 466016, 731623], [3615279, 2697674], [], [888301], [], [2558343],
    [], [2623813], [], [688489], []]
theorem cut_r2_x8 : validRepRound 18 30 moves L2 L3 8 quadCut3r2_cuts_r2_x8 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x9` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x9 : List (List Nat) :=
  [[], [733216], [1673669], [3381571, 2332768, 2332864, 2332992, 3381574, 694720, 530880, 399810],
    [534055, 864679, 844035], [459279, 735756], [202176, 891200, 908645, 262629, 903552],
    [1980905, 1802668], [], [], [], [2925994], [364066], [], [2461218], [1514984], [], [],
    [3841475, 563496], [1245569], [1345667, 2593186], [302602, 3843395, 2800963, 3448131, 2596163,
    1451435, 1482051, 2798915, 3743043], [500833, 501194, 1880617], [3974432]]
theorem cut_r2_x9 : validRepRound 18 30 moves L2 L3 9 quadCut3r2_cuts_r2_x9 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x10` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x10 : List (List Nat) :=
  [[], [435298], [], [636460, 728424], [4000166, 592064], [], [], [4000166], [], [], [], [3448354,
    2532898, 2399296, 2394668, 767523, 908547], [1710209, 668866, 435394, 1713346, 5546475,
    958825, 437792, 977456, 1994145], [], [2932129], [2765162, 1654150, 870927, 498881], [], [],
    [3949064, 3990063], [], [667843], [], [557608, 658980], [1954282, 1959402]]
theorem cut_r2_x10 : validRepRound 18 30 moves L2 L3 10 quadCut3r2_cuts_r2_x10 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r2_cuts_r2_x11` for the quad cut3r2 case. -/
noncomputable def quadCut3r2_cuts_r2_x11 : List (List Nat) :=
  [[], [1988108], [668173, 626114], [], [], [735791, 559459], [2023977], [], [], [], [], [], [],
    [], [], [], [], [], [3648034, 2425345], [836801], [], [3743235, 2328096], [], [904352]]
theorem cut_r2_x11 : validRepRound 18 30 moves L2 L3 11 quadCut3r2_cuts_r2_x11 = true := by
  decide +kernel

end Sun273568.Quad.Prune3
