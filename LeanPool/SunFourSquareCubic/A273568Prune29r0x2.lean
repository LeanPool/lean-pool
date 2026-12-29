/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch8

/-! # Prune29r0x2 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x2` for the prune29r0x2 case. -/
noncomputable def r0x2 : List Cut :=
  r0x2Chunk0 ++ r0x2Chunk1 ++ r0x2Chunk2 ++ r0x2Chunk3 ++ r0x2Chunk4 ++ r0x2Chunk5 ++ r0x2Chunk6
  ++ r0x2Chunk7 ++ r0x2Chunk8 ++ r0x2Chunk9 ++ r0x2Chunk10 ++ r0x2Chunk11 ++ r0x2Chunk12 ++
  r0x2Chunk13 ++ r0x2Chunk14 ++ r0x2Chunk15 ++ r0x2Chunk16 ++ r0x2Chunk17 ++ r0x2Chunk18 ++
  r0x2Chunk19 ++ r0x2Chunk20 ++ r0x2Chunk21 ++ r0x2Chunk22 ++ r0x2Chunk23 ++ r0x2Chunk24 ++
  r0x2Chunk25 ++ r0x2Chunk26 ++ r0x2Chunk27 ++ r0x2Chunk28 ++ r0x2Chunk29 ++ r0x2Chunk30 ++
  r0x2Chunk31 ++ r0x2Chunk32 ++ r0x2Chunk33 ++ r0x2Chunk34 ++ r0x2Chunk35 ++ r0x2Chunk36 ++
  r0x2Chunk37 ++ r0x2Chunk38 ++ r0x2Chunk39 ++ r0x2Chunk40

theorem okr0x2 : validRow layer0 layer1 (1,0,3) r0x2 = true := by
  simp only [validRow, r0x2, removed_append,
    r0x2Chunk0_checked, r0x2Chunk1_checked, r0x2Chunk2_checked, r0x2Chunk3_checked,
    r0x2Chunk4_checked, r0x2Chunk5_checked, r0x2Chunk6_checked, r0x2Chunk7_checked,
    r0x2Chunk8_checked, r0x2Chunk9_checked, r0x2Chunk10_checked, r0x2Chunk11_checked,
    r0x2Chunk12_checked, r0x2Chunk13_checked, r0x2Chunk14_checked, r0x2Chunk15_checked,
    r0x2Chunk16_checked, r0x2Chunk17_checked, r0x2Chunk18_checked, r0x2Chunk19_checked,
    r0x2Chunk20_checked, r0x2Chunk21_checked, r0x2Chunk22_checked, r0x2Chunk23_checked,
    r0x2Chunk24_checked, r0x2Chunk25_checked, r0x2Chunk26_checked, r0x2Chunk27_checked,
    r0x2Chunk28_checked, r0x2Chunk29_checked, r0x2Chunk30_checked, r0x2Chunk31_checked,
    r0x2Chunk32_checked, r0x2Chunk33_checked, r0x2Chunk34_checked, r0x2Chunk35_checked,
    r0x2Chunk36_checked, r0x2Chunk37_checked, r0x2Chunk38_checked, r0x2Chunk39_checked,
    r0x2Chunk40_checked]
  decide +kernel

end Sun273568.Prune29
