/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Batch0
public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Batch1
public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Batch2
public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Batch3

/-! # Pruner0x4 -/

@[expose] public section

namespace Sun273568.Prune17


/-- Ordered certificate data `r0x4` for the pruner0x4 case. -/
noncomputable def r0x4 : List Cut :=
  r0x4Chunk0 ++ r0x4Chunk1 ++ r0x4Chunk2 ++ r0x4Chunk3 ++ r0x4Chunk4 ++ r0x4Chunk5 ++ r0x4Chunk6
  ++ r0x4Chunk7 ++ r0x4Chunk8 ++ r0x4Chunk9 ++ r0x4Chunk10 ++ r0x4Chunk11 ++ r0x4Chunk12 ++
  r0x4Chunk13 ++ r0x4Chunk14 ++ r0x4Chunk15 ++ r0x4Chunk16 ++ r0x4Chunk17 ++ r0x4Chunk18

theorem okr0x4 : validRow layer0 layer1 (2,1,4) r0x4 = true := by
  simp only [validRow, r0x4, removed_append,
    r0x4Chunk0_checked, r0x4Chunk1_checked, r0x4Chunk2_checked, r0x4Chunk3_checked,
    r0x4Chunk4_checked, r0x4Chunk5_checked, r0x4Chunk6_checked, r0x4Chunk7_checked,
    r0x4Chunk8_checked, r0x4Chunk9_checked, r0x4Chunk10_checked, r0x4Chunk11_checked,
    r0x4Chunk12_checked, r0x4Chunk13_checked, r0x4Chunk14_checked, r0x4Chunk15_checked,
    r0x4Chunk16_checked, r0x4Chunk17_checked, r0x4Chunk18_checked]
  decide +kernel

end Sun273568.Prune17
