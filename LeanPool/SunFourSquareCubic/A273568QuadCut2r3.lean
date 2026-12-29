/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r3 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r3_cuts_r3_x0` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x0 : validRepRound 18 24 moves L3 L4 0 quadCut2r3_cuts_r3_x0 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x1` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x1 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x1 : validRepRound 18 24 moves L3 L4 1 quadCut2r3_cuts_r3_x1 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x2` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x2 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [233891], [],
    [742752], [], []]
theorem cut_r3_x2 : validRepRound 18 24 moves L3 L4 2 quadCut2r3_cuts_r3_x2 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x3` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x3 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [702921], [], [], [], [], [], [], [], [], [], [],
    [], []]
theorem cut_r3_x3 : validRepRound 18 24 moves L3 L4 3 quadCut2r3_cuts_r3_x3 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x4` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x4 : List (List Nat) :=
  [[], [436550], [], [535077], [], [], [], [], [], [], [], [3876389, 2834981], [], [], [], [], [],
    [], [], [], [], [], [], []]
theorem cut_r3_x4 : validRepRound 18 24 moves L3 L4 4 quadCut2r3_cuts_r3_x4 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x5` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x5 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x5 : validRepRound 18 24 moves L3 L4 5 quadCut2r3_cuts_r3_x5 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x6` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x6 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x6 : validRepRound 18 24 moves L3 L4 6 quadCut2r3_cuts_r3_x6 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x7` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x7 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x7 : validRepRound 18 24 moves L3 L4 7 quadCut2r3_cuts_r3_x7 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x8` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x8 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x8 : validRepRound 18 24 moves L3 L4 8 quadCut2r3_cuts_r3_x8 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x9` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x9 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2327968,
    2557344], [], []]
theorem cut_r3_x9 : validRepRound 18 24 moves L3 L4 9 quadCut2r3_cuts_r3_x9 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x10` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x10 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x10 : validRepRound 18 24 moves L3 L4 10 quadCut2r3_cuts_r3_x10 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3_cuts_r3_x11` for the quad cut2r3 case. -/
noncomputable def quadCut2r3_cuts_r3_x11 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x11 : validRepRound 18 24 moves L3 L4 11 quadCut2r3_cuts_r3_x11 = true := by
  decide +kernel

end Sun273568.Quad.Prune2
