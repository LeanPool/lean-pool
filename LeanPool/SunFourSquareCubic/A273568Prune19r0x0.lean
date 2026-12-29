/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19Combine
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x0Group0
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x0Group1
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x0Group2
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x0Group3

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune19

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x0 : List Cut :=
  r0x0Group0 ++ r0x0Group1 ++ r0x0Group2 ++ r0x0Group3

theorem okr0x0 : validRow layer0 layer1 (0,1,3) r0x0 = true := by
  have checked : removed layer0 (0,1,3) r0x0 =
      r0x0Group0Mask ||| r0x0Group1Mask ||| r0x0Group2Mask ||| r0x0Group3Mask :=
    removed_combine (removed_combine (removed_combine (r0x0Group0_checked)
      r0x0Group1_checked) r0x0Group2_checked) r0x0Group3_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune19
