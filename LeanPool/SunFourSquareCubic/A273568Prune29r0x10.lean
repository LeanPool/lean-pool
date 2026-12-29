/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch9

/-! # Prune29r0x10 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x10` for the prune29r0x10 case. -/
noncomputable def r0x10 : List Cut :=
  r0x10Chunk0 ++ r0x10Chunk1 ++ r0x10Chunk2 ++ r0x10Chunk3 ++ r0x10Chunk4 ++ r0x10Chunk5 ++
  r0x10Chunk6 ++ r0x10Chunk7 ++ r0x10Chunk8 ++ r0x10Chunk9 ++ r0x10Chunk10 ++ r0x10Chunk11 ++
  r0x10Chunk12 ++ r0x10Chunk13 ++ r0x10Chunk14 ++ r0x10Chunk15 ++ r0x10Chunk16 ++ r0x10Chunk17 ++
  r0x10Chunk18 ++ r0x10Chunk19 ++ r0x10Chunk20 ++ r0x10Chunk21 ++ r0x10Chunk22 ++ r0x10Chunk23 ++
  r0x10Chunk24 ++ r0x10Chunk25 ++ r0x10Chunk26 ++ r0x10Chunk27 ++ r0x10Chunk28 ++ r0x10Chunk29 ++
  r0x10Chunk30 ++ r0x10Chunk31 ++ r0x10Chunk32 ++ r0x10Chunk33 ++ r0x10Chunk34 ++ r0x10Chunk35 ++
  r0x10Chunk36 ++ r0x10Chunk37 ++ r0x10Chunk38 ++ r0x10Chunk39 ++ r0x10Chunk40 ++ r0x10Chunk41 ++
  r0x10Chunk42 ++ r0x10Chunk43 ++ r0x10Chunk44 ++ r0x10Chunk45

theorem okr0x10 : validRow layer0 layer1 (5,2,5) r0x10 = true := by
  simp only [validRow, r0x10, removed_append,
    r0x10Chunk0_checked, r0x10Chunk1_checked, r0x10Chunk2_checked, r0x10Chunk3_checked,
    r0x10Chunk4_checked, r0x10Chunk5_checked, r0x10Chunk6_checked, r0x10Chunk7_checked,
    r0x10Chunk8_checked, r0x10Chunk9_checked, r0x10Chunk10_checked, r0x10Chunk11_checked,
    r0x10Chunk12_checked, r0x10Chunk13_checked, r0x10Chunk14_checked, r0x10Chunk15_checked,
    r0x10Chunk16_checked, r0x10Chunk17_checked, r0x10Chunk18_checked, r0x10Chunk19_checked,
    r0x10Chunk20_checked, r0x10Chunk21_checked, r0x10Chunk22_checked, r0x10Chunk23_checked,
    r0x10Chunk24_checked, r0x10Chunk25_checked, r0x10Chunk26_checked, r0x10Chunk27_checked,
    r0x10Chunk28_checked, r0x10Chunk29_checked, r0x10Chunk30_checked, r0x10Chunk31_checked,
    r0x10Chunk32_checked, r0x10Chunk33_checked, r0x10Chunk34_checked, r0x10Chunk35_checked,
    r0x10Chunk36_checked, r0x10Chunk37_checked, r0x10Chunk38_checked, r0x10Chunk39_checked,
    r0x10Chunk40_checked, r0x10Chunk41_checked, r0x10Chunk42_checked, r0x10Chunk43_checked,
    r0x10Chunk44_checked, r0x10Chunk45_checked]
  decide +kernel

end Sun273568.Prune29
