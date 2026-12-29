/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Group7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Group8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Group9

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x3 : List Cut :=
  r0x3Group0 ++ r0x3Group1 ++ r0x3Group2 ++ r0x3Group3 ++ r0x3Group4 ++ r0x3Group5 ++ r0x3Group6
  ++ r0x3Group7 ++ r0x3Group8 ++ r0x3Group9

theorem okr0x3 : validRow layer0 layer1 (1,2,4) r0x3 = true := by
  have checked : removed layer0 (1,2,4) r0x3 =
      r0x3Group0Mask ||| r0x3Group1Mask ||| r0x3Group2Mask ||| r0x3Group3Mask |||
      r0x3Group4Mask ||| r0x3Group5Mask ||| r0x3Group6Mask ||| r0x3Group7Mask |||
      r0x3Group8Mask ||| r0x3Group9Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (removed_combine
      (r0x3Group0_checked) r0x3Group1_checked) r0x3Group2_checked) r0x3Group3_checked)
      r0x3Group4_checked) r0x3Group5_checked) r0x3Group6_checked) r0x3Group7_checked)
      r0x3Group8_checked) r0x3Group9_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
