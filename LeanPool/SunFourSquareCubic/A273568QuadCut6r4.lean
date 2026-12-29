/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r4 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut6r4_cuts_r4_x0` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x0 : List (List Nat) :=
  [[], [], [797095], [], [], [], [], [], [], [], [], [], [], [759232], [], [], [], [], [], [], [],
    [], [], []]
theorem cut_r4_x0 : validRepRound 20 30 moves L4 L5 0 quadCut6r4_cuts_r4_x0 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x1` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x1 : List (List Nat) :=
  [[], [], [], [2700844], [], [], [], [2637356], [2637391], [], [], [], [2700879], [], [], [], [],
    [], [], [], [], [], [], []]
theorem cut_r4_x1 : validRepRound 20 30 moves L4 L5 1 quadCut6r4_cuts_r4_x1 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x2` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x2 : List (List Nat) :=
  [[1484385, 2873889], [], [2326758, 786662, 1841344, 1841472], [], [], [], [], [], [], [1849761],
    [], [1786439], [2395168, 724000, 1777856, 1777926], [], [2941383, 1678823], [], [], [], [],
    [876897], [], [741671], [], []]
theorem cut_r4_x2 : validRepRound 20 30 moves L4 L5 2 quadCut6r4_cuts_r4_x2 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x3` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x3 : List (List Nat) :=
  [[], [], [], [2623842], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], []]
theorem cut_r4_x3 : validRepRound 20 30 moves L4 L5 3 quadCut6r4_cuts_r4_x3 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x4` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x4 : List (List Nat) :=
  [[807532], [], [], [5001834], [], [], [], [], [627041, 2462177, 2462187, 2724896], [790880,
    806240], [3772896, 627179, 2462187, 628193, 627744], [4821536, 4821547, 626784, 627043,
    627235, 5869632, 5869922, 4821538, 626786, 4919842, 4935202], [], [], [], [], [899365], [],
    [], [], [2625856, 2954848, 528864], [], [2954848, 528704, 2954272], []]
theorem cut_r4_x4 : validRepRound 20 30 moves L4 L5 4 quadCut6r4_cuts_r4_x4 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x5` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x5 : List (List Nat) :=
  [[], [], [], [2906241], [], [], [], [2805889], [], [], [601549], [], [], [501360], [], [], [],
    [], [365986], [], [], [303616], [], []]
theorem cut_r4_x5 : validRepRound 20 30 moves L4 L5 5 quadCut6r4_cuts_r4_x5 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x6` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x6 : List (List Nat) :=
  [[836933, 2820685, 2794095], [], [], [738764], [], [], [], [], [], [], [], [], [], [802352],
    [2886221, 769283, 2988655], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x6 : validRepRound 20 30 moves L4 L5 6 quadCut6r4_cuts_r4_x6 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x7` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x7 : List (List Nat) :=
  [[], [], [], [2758088], [], [], [564673, 2940294, 493929, 624174], [], [941607], [], [], [],
    [693674], [806149, 938608], [889455, 2264458], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x7 : validRepRound 20 30 moves L4 L5 7 quadCut6r4_cuts_r4_x7 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x8` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x8 : List (List Nat) :=
  [[1415727], [], [], [], [426544, 931177], [432684], [970089, 626124], [631310], [], [], [], [],
    [], [], [1316462], [], [], [], [1989194, 4044396], [], [2023848, 2805263], [], [], []]
theorem cut_r4_x8 : validRepRound 20 30 moves L4 L5 8 quadCut6r4_cuts_r4_x8 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x9` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x9 : List (List Nat) :=
  [[492839], [], [], [], [], [4834916], [], [458880, 459136, 601472, 1507716], [], [], [],
    [2663651, 2962690, 836171], [], [], [], [], [], [], [638304, 2298147], [], [501258, 2658531,
    3026534], [4695362, 4662754, 4695522, 4695586], [2668771], [2933987, 3070411]]
theorem cut_r4_x9 : validRepRound 20 30 moves L4 L5 9 quadCut6r4_cuts_r4_x9 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x10` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x10 : List (List Nat) :=
  [[], [739939], [], [], [], [], [573798], [], [], [], [], [], [329230], [], [3047520, 674049,
    4086049], [], [], [], [1906944], [], [], [], [], [1717571, 426506, 669194, 669187]]
theorem cut_r4_x10 : validRepRound 20 30 moves L4 L5 10 quadCut6r4_cuts_r4_x10 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r4_cuts_r4_x11` for the quad cut6r4 case. -/
noncomputable def quadCut6r4_cuts_r4_x11 : List (List Nat) :=
  [[], [1217006, 3314114], [1707631, 2330127, 664175], [301410], [], [1772110, 2427469, 726606],
    [1317490, 3414624], [364896], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x11 : validRepRound 20 30 moves L4 L5 11 quadCut6r4_cuts_r4_x11 = true := by
  decide +kernel

end Sun273568.Quad.Prune6
