/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Group7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Group8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Group9

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x10 : List Cut :=
  r0x10Group0 ++ r0x10Group1 ++ r0x10Group2 ++ r0x10Group3 ++ r0x10Group4 ++ r0x10Group5 ++
  r0x10Group6 ++ r0x10Group7 ++ r0x10Group8 ++ r0x10Group9

theorem okr0x10 : validRow layer0 layer1 (5,2,5) r0x10 = true := by
  have checked : removed layer0 (5,2,5) r0x10 =
      r0x10Group0Mask ||| r0x10Group1Mask ||| r0x10Group2Mask ||| r0x10Group3Mask |||
      r0x10Group4Mask ||| r0x10Group5Mask ||| r0x10Group6Mask ||| r0x10Group7Mask |||
      r0x10Group8Mask ||| r0x10Group9Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (removed_combine
      (r0x10Group0_checked) r0x10Group1_checked) r0x10Group2_checked) r0x10Group3_checked)
      r0x10Group4_checked) r0x10Group5_checked) r0x10Group6_checked) r0x10Group7_checked)
      r0x10Group8_checked) r0x10Group9_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
