/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves8
public import LeanPool.SunFourSquareCubic.A273568QuadLayers8

/-! # Quad Cut8r4 -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut8r4_cuts_r4_x0` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x0 : validRepRound 24 30 moves L4 L5 0 quadCut8r4_cuts_r4_x0 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x1` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x1 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x1 : validRepRound 24 30 moves L4 L5 1 quadCut8r4_cuts_r4_x1 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x2` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x2 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x2 : validRepRound 24 30 moves L4 L5 2 quadCut8r4_cuts_r4_x2 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x3` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x3 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x3 : validRepRound 24 30 moves L4 L5 3 quadCut8r4_cuts_r4_x3 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x4` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x4 : List (List Nat) :=
  [[], [], [807563], [], [], [723654], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [723654], []]
theorem cut_r4_x4 : validRepRound 24 30 moves L4 L5 4 quadCut8r4_cuts_r4_x4 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x5` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x5 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [876576], [], [], [], [775859], [], [], [], [], [], [], [], [],
    [], [], []]
theorem cut_r4_x5 : validRepRound 24 30 moves L4 L5 5 quadCut8r4_cuts_r4_x5 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x6` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x6 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [235139], [], [], [], [], [],
    [370245], []]
theorem cut_r4_x6 : validRepRound 24 30 moves L4 L5 6 quadCut8r4_cuts_r4_x6 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x7` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x7 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x7 : validRepRound 24 30 moves L4 L5 7 quadCut8r4_cuts_r4_x7 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x8` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x8 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x8 : validRepRound 24 30 moves L4 L5 8 quadCut8r4_cuts_r4_x8 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x9` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x9 : List (List Nat) :=
  [[], [], [], [], [], [], [920259], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], []]
theorem cut_r4_x9 : validRepRound 24 30 moves L4 L5 9 quadCut8r4_cuts_r4_x9 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x10` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x10 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [905674], [], [929289], [], [], [], [], [], [], [], [],
    [], [], []]
theorem cut_r4_x10 : validRepRound 24 30 moves L4 L5 10 quadCut8r4_cuts_r4_x10 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut8r4_cuts_r4_x11` for the quad cut8r4 case. -/
noncomputable def quadCut8r4_cuts_r4_x11 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r4_x11 : validRepRound 24 30 moves L4 L5 11 quadCut8r4_cuts_r4_x11 = true := by
  decide +kernel

end Sun273568.Quad.Prune8
