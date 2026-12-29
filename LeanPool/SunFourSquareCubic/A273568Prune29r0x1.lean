/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Group7

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x1 : List Cut :=
  r0x1Group0 ++ r0x1Group1 ++ r0x1Group2 ++ r0x1Group3 ++ r0x1Group4 ++ r0x1Group5 ++ r0x1Group6
  ++ r0x1Group7

theorem okr0x1 : validRow layer0 layer1 (0,4,4) r0x1 = true := by
  have checked : removed layer0 (0,4,4) r0x1 =
      r0x1Group0Mask ||| r0x1Group1Mask ||| r0x1Group2Mask ||| r0x1Group3Mask |||
      r0x1Group4Mask ||| r0x1Group5Mask ||| r0x1Group6Mask ||| r0x1Group7Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (r0x1Group0_checked) r0x1Group1_checked)
      r0x1Group2_checked) r0x1Group3_checked) r0x1Group4_checked) r0x1Group5_checked)
      r0x1Group6_checked) r0x1Group7_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
