/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Combine
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group9
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Group10

/-! # Checked pruning row -/

@[expose] public section

namespace Sun273568.Prune29

/-- The ordered cuts for this pruning row. -/
noncomputable def r0x6 : List Cut :=
  r0x6Group0 ++ r0x6Group1 ++ r0x6Group2 ++ r0x6Group3 ++ r0x6Group4 ++ r0x6Group5 ++ r0x6Group6
  ++ r0x6Group7 ++ r0x6Group8 ++ r0x6Group9 ++ r0x6Group10

theorem okr0x6 : validRow layer0 layer1 (3,0,1) r0x6 = true := by
  have checked : removed layer0 (3,0,1) r0x6 =
      r0x6Group0Mask ||| r0x6Group1Mask ||| r0x6Group2Mask ||| r0x6Group3Mask |||
      r0x6Group4Mask ||| r0x6Group5Mask ||| r0x6Group6Mask ||| r0x6Group7Mask |||
      r0x6Group8Mask ||| r0x6Group9Mask ||| r0x6Group10Mask :=
    removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (removed_combine (removed_combine (removed_combine (removed_combine (removed_combine
      (r0x6Group0_checked) r0x6Group1_checked) r0x6Group2_checked) r0x6Group3_checked)
      r0x6Group4_checked) r0x6Group5_checked) r0x6Group6_checked) r0x6Group7_checked)
      r0x6Group8_checked) r0x6Group9_checked) r0x6Group10_checked
  rw [validRow, checked]
  decide +kernel

end Sun273568.Prune29
