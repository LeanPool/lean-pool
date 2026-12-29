/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch9

/-! # Prune29r0x9 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x9` for the prune29r0x9 case. -/
noncomputable def r0x9 : List Cut :=
  r0x9Chunk0 ++ r0x9Chunk1 ++ r0x9Chunk2 ++ r0x9Chunk3 ++ r0x9Chunk4 ++ r0x9Chunk5 ++ r0x9Chunk6
  ++ r0x9Chunk7 ++ r0x9Chunk8 ++ r0x9Chunk9 ++ r0x9Chunk10 ++ r0x9Chunk11 ++ r0x9Chunk12 ++
  r0x9Chunk13 ++ r0x9Chunk14 ++ r0x9Chunk15 ++ r0x9Chunk16 ++ r0x9Chunk17 ++ r0x9Chunk18 ++
  r0x9Chunk19 ++ r0x9Chunk20 ++ r0x9Chunk21 ++ r0x9Chunk22 ++ r0x9Chunk23 ++ r0x9Chunk24 ++
  r0x9Chunk25 ++ r0x9Chunk26 ++ r0x9Chunk27 ++ r0x9Chunk28 ++ r0x9Chunk29 ++ r0x9Chunk30 ++
  r0x9Chunk31 ++ r0x9Chunk32 ++ r0x9Chunk33 ++ r0x9Chunk34 ++ r0x9Chunk35 ++ r0x9Chunk36 ++
  r0x9Chunk37 ++ r0x9Chunk38 ++ r0x9Chunk39 ++ r0x9Chunk40 ++ r0x9Chunk41 ++ r0x9Chunk42 ++
  r0x9Chunk43 ++ r0x9Chunk44 ++ r0x9Chunk45 ++ r0x9Chunk46 ++ r0x9Chunk47 ++ r0x9Chunk48 ++
  r0x9Chunk49

theorem okr0x9 : validRow layer0 layer1 (4,1,2) r0x9 = true := by
  simp only [validRow, r0x9, removed_append,
    r0x9Chunk0_checked, r0x9Chunk1_checked, r0x9Chunk2_checked, r0x9Chunk3_checked,
    r0x9Chunk4_checked, r0x9Chunk5_checked, r0x9Chunk6_checked, r0x9Chunk7_checked,
    r0x9Chunk8_checked, r0x9Chunk9_checked, r0x9Chunk10_checked, r0x9Chunk11_checked,
    r0x9Chunk12_checked, r0x9Chunk13_checked, r0x9Chunk14_checked, r0x9Chunk15_checked,
    r0x9Chunk16_checked, r0x9Chunk17_checked, r0x9Chunk18_checked, r0x9Chunk19_checked,
    r0x9Chunk20_checked, r0x9Chunk21_checked, r0x9Chunk22_checked, r0x9Chunk23_checked,
    r0x9Chunk24_checked, r0x9Chunk25_checked, r0x9Chunk26_checked, r0x9Chunk27_checked,
    r0x9Chunk28_checked, r0x9Chunk29_checked, r0x9Chunk30_checked, r0x9Chunk31_checked,
    r0x9Chunk32_checked, r0x9Chunk33_checked, r0x9Chunk34_checked, r0x9Chunk35_checked,
    r0x9Chunk36_checked, r0x9Chunk37_checked, r0x9Chunk38_checked, r0x9Chunk39_checked,
    r0x9Chunk40_checked, r0x9Chunk41_checked, r0x9Chunk42_checked, r0x9Chunk43_checked,
    r0x9Chunk44_checked, r0x9Chunk45_checked, r0x9Chunk46_checked, r0x9Chunk47_checked,
    r0x9Chunk48_checked, r0x9Chunk49_checked]
  decide +kernel

end Sun273568.Prune29
