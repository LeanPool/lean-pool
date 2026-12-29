/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r3 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r3_cuts_r3_x0` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x0 : validRepRound 18 20 moves L3 L4 0 quadCut1r3_cuts_r3_x0 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x1` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x1 : List (List Nat) :=
  [[], [], [3483085], [], [], [2434539], [], [], [], [], [3483016], [], [], [2434377], [], [], [],
    [], [], [], [], [], [], []]
theorem cut_r3_x1 : validRepRound 18 20 moves L3 L4 1 quadCut1r3_cuts_r3_x1 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x2` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x2 : List (List Nat) :=
  [[464397], [], [], [], [], [], [], [], [], [], [], [], [], [], [560683], [], [], [], [], [], [],
    [], [], []]
theorem cut_r3_x2 : validRepRound 18 20 moves L3 L4 2 quadCut1r3_cuts_r3_x2 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x3` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x3 : List (List Nat) :=
  [[], [], [2725154, 295433], [], [], [], [], [], [], [], [536866], [], [], [], [], [], [], [],
    [], [], [], [], [], []]
theorem cut_r3_x3 : validRepRound 18 20 moves L3 L4 3 quadCut1r3_cuts_r3_x3 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x4` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x4 : List (List Nat) :=
  [[], [], [], [], [], [], [], [467434], [], [], [], [2195880, 2502056], [], [], [], [], [], [],
    [], [], [426275], [], [], []]
theorem cut_r3_x4 : validRepRound 18 20 moves L3 L4 4 quadCut1r3_cuts_r3_x4 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x5` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x5 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x5 : validRepRound 18 20 moves L3 L4 5 quadCut1r3_cuts_r3_x5 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x6` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x6 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x6 : validRepRound 18 20 moves L3 L4 6 quadCut1r3_cuts_r3_x6 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x7` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x7 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [536007, 330185, 536009, 327976], [], [],
    [], [], [], [], [], [], [], []]
theorem cut_r3_x7 : validRepRound 18 20 moves L3 L4 7 quadCut1r3_cuts_r3_x7 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x8` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x8 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x8 : validRepRound 18 20 moves L3 L4 8 quadCut1r3_cuts_r3_x8 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x9` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x9 : List (List Nat) :=
  [[], [], [], [], [], [], [], [262636, 557548], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [2432323, 494029, 493600, 567459, 567786, 2657603], [], []]
theorem cut_r3_x9 : validRepRound 18 20 moves L3 L4 9 quadCut1r3_cuts_r3_x9 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x10` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x10 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [557613], [], [], [], [], [], [], [], [], [], [],
    [], []]
theorem cut_r3_x10 : validRepRound 18 20 moves L3 L4 10 quadCut1r3_cuts_r3_x10 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r3_cuts_r3_x11` for the quad cut1r3 case. -/
noncomputable def quadCut1r3_cuts_r3_x11 : List (List Nat) :=
  [[], [538753, 296228], [], [], [], [], [332164, 636032], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], []]
theorem cut_r3_x11 : validRepRound 18 20 moves L3 L4 11 quadCut1r3_cuts_r3_x11 = true := by
  decide +kernel

end Sun273568.Quad.Prune1
