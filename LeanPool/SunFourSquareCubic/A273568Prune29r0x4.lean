/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group9
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group10
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Group11

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x4 : List Cut :=
  r0x4Group0 ++ r0x4Group1 ++ r0x4Group2 ++ r0x4Group3 ++ r0x4Group4 ++ r0x4Group5 ++ r0x4Group6
  ++ r0x4Group7 ++ r0x4Group8 ++ r0x4Group9 ++ r0x4Group10 ++ r0x4Group11

theorem okr0x4 : validRow layer0 layer1 (2,1,4) r0x4 = true := by
  have checked : removed layer0 (2,1,4) r0x4 =
      r0x4Group0Mask ||| r0x4Group1Mask ||| r0x4Group2Mask ||| r0x4Group3Mask |||
      r0x4Group4Mask ||| r0x4Group5Mask ||| r0x4Group6Mask ||| r0x4Group7Mask |||
      r0x4Group8Mask ||| r0x4Group9Mask ||| r0x4Group10Mask ||| r0x4Group11Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (r0x4Group0_checked) r0x4Group1_checked) r0x4Group2_checked)
      r0x4Group3_checked) r0x4Group4_checked) r0x4Group5_checked) r0x4Group6_checked)
      r0x4Group7_checked) r0x4Group8_checked) r0x4Group9_checked) r0x4Group10_checked)
      r0x4Group11_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
