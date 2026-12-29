/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch9

/-! # Prune29r0x8 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x8` for the prune29r0x8 case. -/
noncomputable def r0x8 : List Cut :=
  r0x8Chunk0 ++ r0x8Chunk1 ++ r0x8Chunk2 ++ r0x8Chunk3 ++ r0x8Chunk4 ++ r0x8Chunk5 ++ r0x8Chunk6
  ++ r0x8Chunk7 ++ r0x8Chunk8 ++ r0x8Chunk9 ++ r0x8Chunk10 ++ r0x8Chunk11 ++ r0x8Chunk12 ++
  r0x8Chunk13 ++ r0x8Chunk14 ++ r0x8Chunk15 ++ r0x8Chunk16 ++ r0x8Chunk17 ++ r0x8Chunk18 ++
  r0x8Chunk19 ++ r0x8Chunk20 ++ r0x8Chunk21 ++ r0x8Chunk22 ++ r0x8Chunk23 ++ r0x8Chunk24 ++
  r0x8Chunk25 ++ r0x8Chunk26 ++ r0x8Chunk27 ++ r0x8Chunk28 ++ r0x8Chunk29 ++ r0x8Chunk30 ++
  r0x8Chunk31 ++ r0x8Chunk32 ++ r0x8Chunk33 ++ r0x8Chunk34 ++ r0x8Chunk35 ++ r0x8Chunk36 ++
  r0x8Chunk37 ++ r0x8Chunk38 ++ r0x8Chunk39 ++ r0x8Chunk40 ++ r0x8Chunk41 ++ r0x8Chunk42 ++
  r0x8Chunk43 ++ r0x8Chunk44 ++ r0x8Chunk45 ++ r0x8Chunk46 ++ r0x8Chunk47 ++ r0x8Chunk48

theorem okr0x8 : validRow layer0 layer1 (4,0,4) r0x8 = true := by
  simp only [validRow, r0x8, removed_append,
    r0x8Chunk0_checked, r0x8Chunk1_checked, r0x8Chunk2_checked, r0x8Chunk3_checked,
    r0x8Chunk4_checked, r0x8Chunk5_checked, r0x8Chunk6_checked, r0x8Chunk7_checked,
    r0x8Chunk8_checked, r0x8Chunk9_checked, r0x8Chunk10_checked, r0x8Chunk11_checked,
    r0x8Chunk12_checked, r0x8Chunk13_checked, r0x8Chunk14_checked, r0x8Chunk15_checked,
    r0x8Chunk16_checked, r0x8Chunk17_checked, r0x8Chunk18_checked, r0x8Chunk19_checked,
    r0x8Chunk20_checked, r0x8Chunk21_checked, r0x8Chunk22_checked, r0x8Chunk23_checked,
    r0x8Chunk24_checked, r0x8Chunk25_checked, r0x8Chunk26_checked, r0x8Chunk27_checked,
    r0x8Chunk28_checked, r0x8Chunk29_checked, r0x8Chunk30_checked, r0x8Chunk31_checked,
    r0x8Chunk32_checked, r0x8Chunk33_checked, r0x8Chunk34_checked, r0x8Chunk35_checked,
    r0x8Chunk36_checked, r0x8Chunk37_checked, r0x8Chunk38_checked, r0x8Chunk39_checked,
    r0x8Chunk40_checked, r0x8Chunk41_checked, r0x8Chunk42_checked, r0x8Chunk43_checked,
    r0x8Chunk44_checked, r0x8Chunk45_checked, r0x8Chunk46_checked, r0x8Chunk47_checked,
    r0x8Chunk48_checked]
  decide +kernel

end Sun273568.Prune29
