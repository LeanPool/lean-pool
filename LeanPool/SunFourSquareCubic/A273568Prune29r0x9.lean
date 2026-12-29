/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Group7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Group8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Group9

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x9 : List Cut :=
  r0x9Group0 ++ r0x9Group1 ++ r0x9Group2 ++ r0x9Group3 ++ r0x9Group4 ++ r0x9Group5 ++ r0x9Group6
  ++ r0x9Group7 ++ r0x9Group8 ++ r0x9Group9

theorem okr0x9 : validRow layer0 layer1 (4,1,2) r0x9 = true := by
  have checked : removed layer0 (4,1,2) r0x9 =
      r0x9Group0Mask ||| r0x9Group1Mask ||| r0x9Group2Mask ||| r0x9Group3Mask |||
      r0x9Group4Mask ||| r0x9Group5Mask ||| r0x9Group6Mask ||| r0x9Group7Mask |||
      r0x9Group8Mask ||| r0x9Group9Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (removed_combine
      (r0x9Group0_checked) r0x9Group1_checked) r0x9Group2_checked) r0x9Group3_checked)
      r0x9Group4_checked) r0x9Group5_checked) r0x9Group6_checked) r0x9Group7_checked)
      r0x9Group8_checked) r0x9Group9_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
