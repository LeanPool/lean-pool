/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PruneCombine
public import LeanPool.SunFourSquareCubic.A273568Pruner0x11Group0
public import LeanPool.SunFourSquareCubic.A273568Pruner0x11Group1
public import LeanPool.SunFourSquareCubic.A273568Pruner0x11Group2

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune17

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x11 : List Cut :=
  r0x11Group0 ++ r0x11Group1 ++ r0x11Group2

theorem okr0x11 : validRow layer0 layer1 (5,3,3) r0x11 = true := by
  have checked : removed layer0 (5,3,3) r0x11 =
      r0x11Group0Mask ||| r0x11Group1Mask ||| r0x11Group2Mask :=
    removed_combine (removed_combine (r0x11Group0_checked) r0x11Group1_checked)
      r0x11Group2_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune17
