/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch9

/-! # Prune29r0x3 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x3` for the prune29r0x3 case. -/
noncomputable def r0x3 : List Cut :=
  r0x3Chunk0 ++ r0x3Chunk1 ++ r0x3Chunk2 ++ r0x3Chunk3 ++ r0x3Chunk4 ++ r0x3Chunk5 ++ r0x3Chunk6
  ++ r0x3Chunk7 ++ r0x3Chunk8 ++ r0x3Chunk9 ++ r0x3Chunk10 ++ r0x3Chunk11 ++ r0x3Chunk12 ++
  r0x3Chunk13 ++ r0x3Chunk14 ++ r0x3Chunk15 ++ r0x3Chunk16 ++ r0x3Chunk17 ++ r0x3Chunk18 ++
  r0x3Chunk19 ++ r0x3Chunk20 ++ r0x3Chunk21 ++ r0x3Chunk22 ++ r0x3Chunk23 ++ r0x3Chunk24 ++
  r0x3Chunk25 ++ r0x3Chunk26 ++ r0x3Chunk27 ++ r0x3Chunk28 ++ r0x3Chunk29 ++ r0x3Chunk30 ++
  r0x3Chunk31 ++ r0x3Chunk32 ++ r0x3Chunk33 ++ r0x3Chunk34 ++ r0x3Chunk35 ++ r0x3Chunk36 ++
  r0x3Chunk37 ++ r0x3Chunk38 ++ r0x3Chunk39 ++ r0x3Chunk40 ++ r0x3Chunk41 ++ r0x3Chunk42 ++
  r0x3Chunk43 ++ r0x3Chunk44 ++ r0x3Chunk45 ++ r0x3Chunk46 ++ r0x3Chunk47

theorem okr0x3 : validRow layer0 layer1 (1,2,4) r0x3 = true := by
  simp only [validRow, r0x3, removed_append,
    r0x3Chunk0_checked, r0x3Chunk1_checked, r0x3Chunk2_checked, r0x3Chunk3_checked,
    r0x3Chunk4_checked, r0x3Chunk5_checked, r0x3Chunk6_checked, r0x3Chunk7_checked,
    r0x3Chunk8_checked, r0x3Chunk9_checked, r0x3Chunk10_checked, r0x3Chunk11_checked,
    r0x3Chunk12_checked, r0x3Chunk13_checked, r0x3Chunk14_checked, r0x3Chunk15_checked,
    r0x3Chunk16_checked, r0x3Chunk17_checked, r0x3Chunk18_checked, r0x3Chunk19_checked,
    r0x3Chunk20_checked, r0x3Chunk21_checked, r0x3Chunk22_checked, r0x3Chunk23_checked,
    r0x3Chunk24_checked, r0x3Chunk25_checked, r0x3Chunk26_checked, r0x3Chunk27_checked,
    r0x3Chunk28_checked, r0x3Chunk29_checked, r0x3Chunk30_checked, r0x3Chunk31_checked,
    r0x3Chunk32_checked, r0x3Chunk33_checked, r0x3Chunk34_checked, r0x3Chunk35_checked,
    r0x3Chunk36_checked, r0x3Chunk37_checked, r0x3Chunk38_checked, r0x3Chunk39_checked,
    r0x3Chunk40_checked, r0x3Chunk41_checked, r0x3Chunk42_checked, r0x3Chunk43_checked,
    r0x3Chunk44_checked, r0x3Chunk45_checked, r0x3Chunk46_checked, r0x3Chunk47_checked]
  decide +kernel

end Sun273568.Prune29
