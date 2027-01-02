/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves5
public import LeanPool.SunFourSquareCubic.A273568QuadLayers5

/-! # Quad Cut5r4 -/

@[expose] public section

namespace Sun273568.Quad.Prune5
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut5r4CutsR4X0` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [598276], [],
    [], [699747]]
theorem cut_r4_x0 : validRepRound 20 24 moves L4 L5 0 quadCut5r4CutsR4X0 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X1` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X1 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [692322], [], [], [593060],
    [721088], [], [], [564449]]
theorem cut_r4_x1 : validRepRound 20 24 moves L4 L5 1 quadCut5r4CutsR4X1 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X2` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X2 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x2 : validRepRound 20 24 moves L4 L5 2 quadCut5r4CutsR4X2 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X3` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X3 : List (List Nat) :=
  [[], [], [], [], [], [], [659715], [], [], [], [], [], [], [], [], [], [], [], [673025], [], [],
    [], [], []]
theorem cut_r4_x3 : validRepRound 20 24 moves L4 L5 3 quadCut5r4CutsR4X3 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X4` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X4 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x4 : validRepRound 20 24 moves L4 L5 4 quadCut5r4CutsR4X4 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X5` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X5 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x5 : validRepRound 20 24 moves L4 L5 5 quadCut5r4CutsR4X5 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X6` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X6 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x6 : validRepRound 20 24 moves L4 L5 6 quadCut5r4CutsR4X6 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X7` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X7 : List (List Nat) :=
  [[], [], [], [], [3910091], [], [], [], [], [], [], [], [], [], [], [], [2662856], [], [], [],
    [], [], [], []]
theorem cut_r4_x7 : validRepRound 20 24 moves L4 L5 7 quadCut5r4CutsR4X7 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X8` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X8 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x8 : validRepRound 20 24 moves L4 L5 8 quadCut5r4CutsR4X8 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X9` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X9 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x9 : validRepRound 20 24 moves L4 L5 9 quadCut5r4CutsR4X9 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X10` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X10 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [367841], [], [], [], [], [], [], [], [], [], [],
    [], []]
theorem cut_r4_x10 : validRepRound 20 24 moves L4 L5 10 quadCut5r4CutsR4X10 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r4CutsR4X11` for the quad cut5r4 case. -/
noncomputable def quadCut5r4CutsR4X11 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x11 : validRepRound 20 24 moves L4 L5 11 quadCut5r4CutsR4X11 = true := by
  decide +kernel

end Sun273568.Quad.Prune5
