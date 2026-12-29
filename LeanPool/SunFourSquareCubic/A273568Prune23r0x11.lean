/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch6
public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch7

/-! # Prune23r0x11 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r0x11` for the prune23r0x11 case. -/
noncomputable def r0x11 : List Cut :=
  r0x11Chunk0 ++ r0x11Chunk1 ++ r0x11Chunk2 ++ r0x11Chunk3 ++ r0x11Chunk4 ++ r0x11Chunk5 ++
  r0x11Chunk6 ++ r0x11Chunk7 ++ r0x11Chunk8 ++ r0x11Chunk9 ++ r0x11Chunk10 ++ r0x11Chunk11 ++
  r0x11Chunk12 ++ r0x11Chunk13 ++ r0x11Chunk14 ++ r0x11Chunk15 ++ r0x11Chunk16 ++ r0x11Chunk17 ++
  r0x11Chunk18 ++ r0x11Chunk19 ++ r0x11Chunk20 ++ r0x11Chunk21 ++ r0x11Chunk22 ++ r0x11Chunk23 ++
  r0x11Chunk24 ++ r0x11Chunk25 ++ r0x11Chunk26 ++ r0x11Chunk27 ++ r0x11Chunk28 ++ r0x11Chunk29 ++
  r0x11Chunk30 ++ r0x11Chunk31 ++ r0x11Chunk32 ++ r0x11Chunk33 ++ r0x11Chunk34 ++ r0x11Chunk35 ++
  r0x11Chunk36

theorem okr0x11 : validRow layer0 layer1 (5,3,3) r0x11 = true := by
  simp only [validRow, r0x11, removed_append,
    r0x11Chunk0_checked, r0x11Chunk1_checked, r0x11Chunk2_checked, r0x11Chunk3_checked,
    r0x11Chunk4_checked, r0x11Chunk5_checked, r0x11Chunk6_checked, r0x11Chunk7_checked,
    r0x11Chunk8_checked, r0x11Chunk9_checked, r0x11Chunk10_checked, r0x11Chunk11_checked,
    r0x11Chunk12_checked, r0x11Chunk13_checked, r0x11Chunk14_checked, r0x11Chunk15_checked,
    r0x11Chunk16_checked, r0x11Chunk17_checked, r0x11Chunk18_checked, r0x11Chunk19_checked,
    r0x11Chunk20_checked, r0x11Chunk21_checked, r0x11Chunk22_checked, r0x11Chunk23_checked,
    r0x11Chunk24_checked, r0x11Chunk25_checked, r0x11Chunk26_checked, r0x11Chunk27_checked,
    r0x11Chunk28_checked, r0x11Chunk29_checked, r0x11Chunk30_checked, r0x11Chunk31_checked,
    r0x11Chunk32_checked, r0x11Chunk33_checked, r0x11Chunk34_checked, r0x11Chunk35_checked,
    r0x11Chunk36_checked]
  decide +kernel

end Sun273568.Prune23
