/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch6

/-! # Prune23r0x6 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r0x6` for the prune23r0x6 case. -/
noncomputable def r0x6 : List Cut :=
  r0x6Chunk0 ++ r0x6Chunk1 ++ r0x6Chunk2 ++ r0x6Chunk3 ++ r0x6Chunk4 ++ r0x6Chunk5 ++ r0x6Chunk6
  ++ r0x6Chunk7 ++ r0x6Chunk8 ++ r0x6Chunk9 ++ r0x6Chunk10 ++ r0x6Chunk11 ++ r0x6Chunk12 ++
  r0x6Chunk13 ++ r0x6Chunk14 ++ r0x6Chunk15 ++ r0x6Chunk16 ++ r0x6Chunk17 ++ r0x6Chunk18 ++
  r0x6Chunk19 ++ r0x6Chunk20 ++ r0x6Chunk21 ++ r0x6Chunk22 ++ r0x6Chunk23 ++ r0x6Chunk24 ++
  r0x6Chunk25 ++ r0x6Chunk26 ++ r0x6Chunk27 ++ r0x6Chunk28 ++ r0x6Chunk29 ++ r0x6Chunk30

theorem okr0x6 : validRow layer0 layer1 (3,0,1) r0x6 = true := by
  simp only [validRow, r0x6, removed_append,
    r0x6Chunk0_checked, r0x6Chunk1_checked, r0x6Chunk2_checked, r0x6Chunk3_checked,
    r0x6Chunk4_checked, r0x6Chunk5_checked, r0x6Chunk6_checked, r0x6Chunk7_checked,
    r0x6Chunk8_checked, r0x6Chunk9_checked, r0x6Chunk10_checked, r0x6Chunk11_checked,
    r0x6Chunk12_checked, r0x6Chunk13_checked, r0x6Chunk14_checked, r0x6Chunk15_checked,
    r0x6Chunk16_checked, r0x6Chunk17_checked, r0x6Chunk18_checked, r0x6Chunk19_checked,
    r0x6Chunk20_checked, r0x6Chunk21_checked, r0x6Chunk22_checked, r0x6Chunk23_checked,
    r0x6Chunk24_checked, r0x6Chunk25_checked, r0x6Chunk26_checked, r0x6Chunk27_checked,
    r0x6Chunk28_checked, r0x6Chunk29_checked, r0x6Chunk30_checked]
  decide +kernel

end Sun273568.Prune23
