/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch9

/-! # Prune29r0x0 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x0` for the prune29r0x0 case. -/
noncomputable def r0x0 : List Cut :=
  r0x0Chunk0 ++ r0x0Chunk1 ++ r0x0Chunk2 ++ r0x0Chunk3 ++ r0x0Chunk4 ++ r0x0Chunk5 ++ r0x0Chunk6
  ++ r0x0Chunk7 ++ r0x0Chunk8 ++ r0x0Chunk9 ++ r0x0Chunk10 ++ r0x0Chunk11 ++ r0x0Chunk12 ++
  r0x0Chunk13 ++ r0x0Chunk14 ++ r0x0Chunk15 ++ r0x0Chunk16 ++ r0x0Chunk17 ++ r0x0Chunk18 ++
  r0x0Chunk19 ++ r0x0Chunk20 ++ r0x0Chunk21 ++ r0x0Chunk22 ++ r0x0Chunk23 ++ r0x0Chunk24 ++
  r0x0Chunk25 ++ r0x0Chunk26 ++ r0x0Chunk27 ++ r0x0Chunk28 ++ r0x0Chunk29 ++ r0x0Chunk30 ++
  r0x0Chunk31 ++ r0x0Chunk32 ++ r0x0Chunk33 ++ r0x0Chunk34 ++ r0x0Chunk35 ++ r0x0Chunk36 ++
  r0x0Chunk37 ++ r0x0Chunk38 ++ r0x0Chunk39 ++ r0x0Chunk40 ++ r0x0Chunk41 ++ r0x0Chunk42 ++
  r0x0Chunk43 ++ r0x0Chunk44 ++ r0x0Chunk45 ++ r0x0Chunk46 ++ r0x0Chunk47 ++ r0x0Chunk48

theorem okr0x0 : validRow layer0 layer1 (0,1,3) r0x0 = true := by
  simp only [validRow, r0x0, removed_append,
    r0x0Chunk0_checked, r0x0Chunk1_checked, r0x0Chunk2_checked, r0x0Chunk3_checked,
    r0x0Chunk4_checked, r0x0Chunk5_checked, r0x0Chunk6_checked, r0x0Chunk7_checked,
    r0x0Chunk8_checked, r0x0Chunk9_checked, r0x0Chunk10_checked, r0x0Chunk11_checked,
    r0x0Chunk12_checked, r0x0Chunk13_checked, r0x0Chunk14_checked, r0x0Chunk15_checked,
    r0x0Chunk16_checked, r0x0Chunk17_checked, r0x0Chunk18_checked, r0x0Chunk19_checked,
    r0x0Chunk20_checked, r0x0Chunk21_checked, r0x0Chunk22_checked, r0x0Chunk23_checked,
    r0x0Chunk24_checked, r0x0Chunk25_checked, r0x0Chunk26_checked, r0x0Chunk27_checked,
    r0x0Chunk28_checked, r0x0Chunk29_checked, r0x0Chunk30_checked, r0x0Chunk31_checked,
    r0x0Chunk32_checked, r0x0Chunk33_checked, r0x0Chunk34_checked, r0x0Chunk35_checked,
    r0x0Chunk36_checked, r0x0Chunk37_checked, r0x0Chunk38_checked, r0x0Chunk39_checked,
    r0x0Chunk40_checked, r0x0Chunk41_checked, r0x0Chunk42_checked, r0x0Chunk43_checked,
    r0x0Chunk44_checked, r0x0Chunk45_checked, r0x0Chunk46_checked, r0x0Chunk47_checked,
    r0x0Chunk48_checked]
  decide +kernel

end Sun273568.Prune29
