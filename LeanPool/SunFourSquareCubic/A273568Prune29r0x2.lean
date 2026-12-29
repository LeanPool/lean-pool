/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Group7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Group8

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x2 : List Cut :=
  r0x2Group0 ++ r0x2Group1 ++ r0x2Group2 ++ r0x2Group3 ++ r0x2Group4 ++ r0x2Group5 ++ r0x2Group6
  ++ r0x2Group7 ++ r0x2Group8

theorem okr0x2 : validRow layer0 layer1 (1,0,3) r0x2 = true := by
  have checked : removed layer0 (1,0,3) r0x2 =
      r0x2Group0Mask ||| r0x2Group1Mask ||| r0x2Group2Mask ||| r0x2Group3Mask |||
      r0x2Group4Mask ||| r0x2Group5Mask ||| r0x2Group6Mask ||| r0x2Group7Mask |||
      r0x2Group8Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (r0x2Group0_checked)
      r0x2Group1_checked) r0x2Group2_checked) r0x2Group3_checked) r0x2Group4_checked)
      r0x2Group5_checked) r0x2Group6_checked) r0x2Group7_checked) r0x2Group8_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
