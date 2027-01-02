/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PruneCombine
public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Group0
public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Group1
public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Group2
public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Group3

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune17

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x4 : List Cut :=
  r0x4Group0 ++ r0x4Group1 ++ r0x4Group2 ++ r0x4Group3

theorem okr0x4 : validRow layer0 layer1 (2,1,4) r0x4 = true := by
  have checked : removed layer0 (2,1,4) r0x4 =
      r0x4Group0Mask ||| r0x4Group1Mask ||| r0x4Group2Mask ||| r0x4Group3Mask :=
    removed_combine (removed_combine (removed_combine (r0x4Group0_checked)
      r0x4Group1_checked) r0x4Group2_checked) r0x4Group3_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune17
