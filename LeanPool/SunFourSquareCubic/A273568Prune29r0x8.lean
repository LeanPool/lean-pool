/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Group7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Group8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Group9

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x8 : List Cut :=
  r0x8Group0 ++ r0x8Group1 ++ r0x8Group2 ++ r0x8Group3 ++ r0x8Group4 ++ r0x8Group5 ++ r0x8Group6
  ++ r0x8Group7 ++ r0x8Group8 ++ r0x8Group9

theorem okr0x8 : validRow layer0 layer1 (4,0,4) r0x8 = true := by
  have checked : removed layer0 (4,0,4) r0x8 =
      r0x8Group0Mask ||| r0x8Group1Mask ||| r0x8Group2Mask ||| r0x8Group3Mask |||
      r0x8Group4Mask ||| r0x8Group5Mask ||| r0x8Group6Mask ||| r0x8Group7Mask |||
      r0x8Group8Mask ||| r0x8Group9Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (removed_combine
      (r0x8Group0_checked) r0x8Group1_checked) r0x8Group2_checked) r0x8Group3_checked)
      r0x8Group4_checked) r0x8Group5_checked) r0x8Group6_checked) r0x8Group7_checked)
      r0x8Group8_checked) r0x8Group9_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
