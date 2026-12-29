/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r3 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r3_cuts_r3_x0` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x0 : validRepRound 18 30 moves L3 L4 0 quadCut3r3_cuts_r3_x0 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x1` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x1 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x1 : validRepRound 18 30 moves L3 L4 1 quadCut3r3_cuts_r3_x1 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x2` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x2 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [762119], [], [], [], [],
    [], [825797]]
theorem cut_r3_x2 : validRepRound 18 30 moves L3 L4 2 quadCut3r3_cuts_r3_x2 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x3` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x3 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [363841], [], [], [],
    [], []]
theorem cut_r3_x3 : validRepRound 18 30 moves L3 L4 3 quadCut3r3_cuts_r3_x3 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x4` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x4 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [5088680], [], [], [], [], [], [], [], [], [], [],
    [], []]
theorem cut_r3_x4 : validRepRound 18 30 moves L3 L4 4 quadCut3r3_cuts_r3_x4 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x5` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x5 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x5 : validRepRound 18 30 moves L3 L4 5 quadCut3r3_cuts_r3_x5 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x6` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x6 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x6 : validRepRound 18 30 moves L3 L4 6 quadCut3r3_cuts_r3_x6 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x7` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x7 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [303393, 1352138, 2564391, 2827720], [],
    [], [], [], [], [], [], [], [], []]
theorem cut_r3_x7 : validRepRound 18 30 moves L3 L4 7 quadCut3r3_cuts_r3_x7 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x8` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x8 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x8 : validRepRound 18 30 moves L3 L4 8 quadCut3r3_cuts_r3_x8 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x9` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x9 : List (List Nat) :=
  [[], [], [], [1284291], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [4889923], [], []]
theorem cut_r3_x9 : validRepRound 18 30 moves L3 L4 9 quadCut3r3_cuts_r3_x9 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x10` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x10 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [937511], [2400514, 3581474, 2990433], [], [], [],
    [], [], [], [], [], [], [], []]
theorem cut_r3_x10 : validRepRound 18 30 moves L3 L4 10 quadCut3r3_cuts_r3_x10 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r3_cuts_r3_x11` for the quad cut3r3 case. -/
noncomputable def quadCut3r3_cuts_r3_x11 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem cut_r3_x11 : validRepRound 18 30 moves L3 L4 11 quadCut3r3_cuts_r3_x11 = true := by
  decide +kernel

end Sun273568.Quad.Prune3
