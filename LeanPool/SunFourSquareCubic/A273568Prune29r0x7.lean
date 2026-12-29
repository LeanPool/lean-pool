/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group9
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group10
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Group11

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x7 : List Cut :=
  r0x7Group0 ++ r0x7Group1 ++ r0x7Group2 ++ r0x7Group3 ++ r0x7Group4 ++ r0x7Group5 ++ r0x7Group6
  ++ r0x7Group7 ++ r0x7Group8 ++ r0x7Group9 ++ r0x7Group10 ++ r0x7Group11

theorem okr0x7 : validRow layer0 layer1 (3,3,5) r0x7 = true := by
  have checked : removed layer0 (3,3,5) r0x7 =
      r0x7Group0Mask ||| r0x7Group1Mask ||| r0x7Group2Mask ||| r0x7Group3Mask |||
      r0x7Group4Mask ||| r0x7Group5Mask ||| r0x7Group6Mask ||| r0x7Group7Mask |||
      r0x7Group8Mask ||| r0x7Group9Mask ||| r0x7Group10Mask ||| r0x7Group11Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (r0x7Group0_checked) r0x7Group1_checked) r0x7Group2_checked)
      r0x7Group3_checked) r0x7Group4_checked) r0x7Group5_checked) r0x7Group6_checked)
      r0x7Group7_checked) r0x7Group8_checked) r0x7Group9_checked) r0x7Group10_checked)
      r0x7Group11_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
