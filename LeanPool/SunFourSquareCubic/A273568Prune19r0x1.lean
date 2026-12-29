/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x1Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x1Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x1Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x1Batch3

/-! # Prune19r0x1 -/

@[expose] public section

namespace Sun273568.Prune19


/-- Ordered certificate data `r0x1` for the prune19r0x1 case. -/
noncomputable def r0x1 : List Cut :=
  r0x1Chunk0 ++ r0x1Chunk1 ++ r0x1Chunk2 ++ r0x1Chunk3 ++ r0x1Chunk4 ++ r0x1Chunk5 ++ r0x1Chunk6
  ++ r0x1Chunk7 ++ r0x1Chunk8 ++ r0x1Chunk9 ++ r0x1Chunk10 ++ r0x1Chunk11 ++ r0x1Chunk12 ++
  r0x1Chunk13 ++ r0x1Chunk14 ++ r0x1Chunk15 ++ r0x1Chunk16 ++ r0x1Chunk17 ++ r0x1Chunk18 ++
  r0x1Chunk19

theorem okr0x1 : validRow layer0 layer1 (0,4,4) r0x1 = true := by
  simp only [validRow, r0x1, removed_append,
    r0x1Chunk0_checked, r0x1Chunk1_checked, r0x1Chunk2_checked, r0x1Chunk3_checked,
    r0x1Chunk4_checked, r0x1Chunk5_checked, r0x1Chunk6_checked, r0x1Chunk7_checked,
    r0x1Chunk8_checked, r0x1Chunk9_checked, r0x1Chunk10_checked, r0x1Chunk11_checked,
    r0x1Chunk12_checked, r0x1Chunk13_checked, r0x1Chunk14_checked, r0x1Chunk15_checked,
    r0x1Chunk16_checked, r0x1Chunk17_checked, r0x1Chunk18_checked, r0x1Chunk19_checked]
  decide +kernel

end Sun273568.Prune19
