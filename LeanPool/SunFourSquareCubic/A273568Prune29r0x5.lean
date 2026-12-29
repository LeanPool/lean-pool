/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group9
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group10
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group11
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group12
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Group13

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x5 : List Cut :=
  r0x5Group0 ++ r0x5Group1 ++ r0x5Group2 ++ r0x5Group3 ++ r0x5Group4 ++ r0x5Group5 ++ r0x5Group6
  ++ r0x5Group7 ++ r0x5Group8 ++ r0x5Group9 ++ r0x5Group10 ++ r0x5Group11 ++ r0x5Group12 ++
  r0x5Group13

theorem okr0x5 : validRow layer0 layer1 (2,5,5) r0x5 = true := by
  have checked : removed layer0 (2,5,5) r0x5 =
      r0x5Group0Mask ||| r0x5Group1Mask ||| r0x5Group2Mask ||| r0x5Group3Mask |||
      r0x5Group4Mask ||| r0x5Group5Mask ||| r0x5Group6Mask ||| r0x5Group7Mask |||
      r0x5Group8Mask ||| r0x5Group9Mask ||| r0x5Group10Mask ||| r0x5Group11Mask |||
      r0x5Group12Mask ||| r0x5Group13Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (r0x5Group0_checked)
      r0x5Group1_checked) r0x5Group2_checked) r0x5Group3_checked) r0x5Group4_checked)
      r0x5Group5_checked) r0x5Group6_checked) r0x5Group7_checked) r0x5Group8_checked)
      r0x5Group9_checked) r0x5Group10_checked) r0x5Group11_checked) r0x5Group12_checked)
      r0x5Group13_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
