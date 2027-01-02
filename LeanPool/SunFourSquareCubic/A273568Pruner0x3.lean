/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x3Batch0
public import LeanPool.SunFourSquareCubic.A273568Pruner0x3Batch1
public import LeanPool.SunFourSquareCubic.A273568Pruner0x3Batch2

/-! # Pruner0x3 -/

@[expose] public section

namespace Sun273568.Prune17


/-- Ordered certificate data `r0x3` for the pruner0x3 case. -/
noncomputable def r0x3 : List Cut :=
  r0x3Chunk0 ++ r0x3Chunk1 ++ r0x3Chunk2 ++ r0x3Chunk3 ++ r0x3Chunk4 ++ r0x3Chunk5 ++ r0x3Chunk6
  ++ r0x3Chunk7 ++ r0x3Chunk8 ++ r0x3Chunk9 ++ r0x3Chunk10 ++ r0x3Chunk11 ++ r0x3Chunk12

theorem okr0x3 : validRow layer0 layer1 (1,2,4) r0x3 = true := by
  simp only [validRow, r0x3, removed_append,
    r0x3Chunk0_checked, r0x3Chunk1_checked, r0x3Chunk2_checked, r0x3Chunk3_checked,
    r0x3Chunk4_checked, r0x3Chunk5_checked, r0x3Chunk6_checked, r0x3Chunk7_checked,
    r0x3Chunk8_checked, r0x3Chunk9_checked, r0x3Chunk10_checked, r0x3Chunk11_checked,
    r0x3Chunk12_checked]
  decide +kernel

end Sun273568.Prune17
