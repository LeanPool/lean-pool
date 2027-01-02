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



/-- Ordered certificate data `quadCut2r3CutsR3X0` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x0 : validRepRound 18 24 moves L3 L4 0 quadCut2r3CutsR3X0 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X1` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X1 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x1 : validRepRound 18 24 moves L3 L4 1 quadCut2r3CutsR3X1 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X2` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X2 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [233891], [],
    [742752], [], []]
theorem cut_r3_x2 : validRepRound 18 24 moves L3 L4 2 quadCut2r3CutsR3X2 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X3` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X3 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [702921], [], [], [], [], [], [], [], [], [], [],
    [], []]
theorem cut_r3_x3 : validRepRound 18 24 moves L3 L4 3 quadCut2r3CutsR3X3 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X4` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X4 : List (List Nat) :=
  [[], [436550], [], [535077], [], [], [], [], [], [], [], [3876389, 2834981], [], [], [], [], [],
    [], [], [], [], [], [], []]
theorem cut_r3_x4 : validRepRound 18 24 moves L3 L4 4 quadCut2r3CutsR3X4 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X5` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X5 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x5 : validRepRound 18 24 moves L3 L4 5 quadCut2r3CutsR3X5 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X6` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X6 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x6 : validRepRound 18 24 moves L3 L4 6 quadCut2r3CutsR3X6 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X7` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X7 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x7 : validRepRound 18 24 moves L3 L4 7 quadCut2r3CutsR3X7 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X8` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X8 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x8 : validRepRound 18 24 moves L3 L4 8 quadCut2r3CutsR3X8 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X9` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X9 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2327968,
    2557344], [], []]
theorem cut_r3_x9 : validRepRound 18 24 moves L3 L4 9 quadCut2r3CutsR3X9 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X10` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X10 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x10 : validRepRound 18 24 moves L3 L4 10 quadCut2r3CutsR3X10 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r3CutsR3X11` for the quad cut2r3 case. -/
noncomputable def quadCut2r3CutsR3X11 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x11 : validRepRound 18 24 moves L3 L4 11 quadCut2r3CutsR3X11 = true := by
  decide +kernel

end Sun273568.Quad.Prune2
