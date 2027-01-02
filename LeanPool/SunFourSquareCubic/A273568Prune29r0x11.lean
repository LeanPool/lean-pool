/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group9
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group10
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group11
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group12
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group13
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group14
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group15
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Group16

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x11 : List Cut :=
  r0x11Group0 ++ r0x11Group1 ++ r0x11Group2 ++ r0x11Group3 ++ r0x11Group4 ++ r0x11Group5 ++
  r0x11Group6 ++ r0x11Group7 ++ r0x11Group8 ++ r0x11Group9 ++ r0x11Group10 ++ r0x11Group11 ++
  r0x11Group12 ++ r0x11Group13 ++ r0x11Group14 ++ r0x11Group15 ++ r0x11Group16

theorem okr0x11 : validRow layer0 layer1 (5,3,3) r0x11 = true := by
  have checked : removed layer0 (5,3,3) r0x11 =
      r0x11Group0Mask ||| r0x11Group1Mask ||| r0x11Group2Mask ||| r0x11Group3Mask |||
      r0x11Group4Mask ||| r0x11Group5Mask ||| r0x11Group6Mask ||| r0x11Group7Mask |||
      r0x11Group8Mask ||| r0x11Group9Mask ||| r0x11Group10Mask ||| r0x11Group11Mask |||
      r0x11Group12Mask ||| r0x11Group13Mask ||| r0x11Group14Mask ||| r0x11Group15Mask |||
      r0x11Group16Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (r0x11Group0_checked) r0x11Group1_checked) r0x11Group2_checked)
      r0x11Group3_checked) r0x11Group4_checked) r0x11Group5_checked) r0x11Group6_checked)
      r0x11Group7_checked) r0x11Group8_checked) r0x11Group9_checked) r0x11Group10_checked)
      r0x11Group11_checked) r0x11Group12_checked) r0x11Group13_checked)
      r0x11Group14_checked) r0x11Group15_checked) r0x11Group16_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
