/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x10Batch0
public import LeanPool.SunFourSquareCubic.A273568Pruner0x10Batch1
public import LeanPool.SunFourSquareCubic.A273568Pruner0x10Batch2
public import LeanPool.SunFourSquareCubic.A273568Pruner0x10Batch3

/-! # Pruner0x10 -/

@[expose] public section

namespace Sun273568.Prune17


/-- Ordered certificate data `r0x10` for the pruner0x10 case. -/
noncomputable def r0x10 : List Cut :=
  r0x10Chunk0 ++ r0x10Chunk1 ++ r0x10Chunk2 ++ r0x10Chunk3 ++ r0x10Chunk4 ++ r0x10Chunk5 ++
  r0x10Chunk6 ++ r0x10Chunk7 ++ r0x10Chunk8 ++ r0x10Chunk9 ++ r0x10Chunk10 ++ r0x10Chunk11 ++
  r0x10Chunk12 ++ r0x10Chunk13 ++ r0x10Chunk14 ++ r0x10Chunk15 ++ r0x10Chunk16 ++ r0x10Chunk17

theorem okr0x10 : validRow layer0 layer1 (5,2,5) r0x10 = true := by
  simp only [validRow, r0x10, removed_append,
    r0x10Chunk0_checked, r0x10Chunk1_checked, r0x10Chunk2_checked, r0x10Chunk3_checked,
    r0x10Chunk4_checked, r0x10Chunk5_checked, r0x10Chunk6_checked, r0x10Chunk7_checked,
    r0x10Chunk8_checked, r0x10Chunk9_checked, r0x10Chunk10_checked, r0x10Chunk11_checked,
    r0x10Chunk12_checked, r0x10Chunk13_checked, r0x10Chunk14_checked, r0x10Chunk15_checked,
    r0x10Chunk16_checked, r0x10Chunk17_checked]
  decide +kernel

end Sun273568.Prune17
