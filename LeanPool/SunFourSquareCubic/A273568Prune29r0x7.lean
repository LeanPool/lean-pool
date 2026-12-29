/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch9
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch10
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch11

/-! # Prune29r0x7 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x7` for the prune29r0x7 case. -/
noncomputable def r0x7 : List Cut :=
  r0x7Chunk0 ++ r0x7Chunk1 ++ r0x7Chunk2 ++ r0x7Chunk3 ++ r0x7Chunk4 ++ r0x7Chunk5 ++ r0x7Chunk6
  ++ r0x7Chunk7 ++ r0x7Chunk8 ++ r0x7Chunk9 ++ r0x7Chunk10 ++ r0x7Chunk11 ++ r0x7Chunk12 ++
  r0x7Chunk13 ++ r0x7Chunk14 ++ r0x7Chunk15 ++ r0x7Chunk16 ++ r0x7Chunk17 ++ r0x7Chunk18 ++
  r0x7Chunk19 ++ r0x7Chunk20 ++ r0x7Chunk21 ++ r0x7Chunk22 ++ r0x7Chunk23 ++ r0x7Chunk24 ++
  r0x7Chunk25 ++ r0x7Chunk26 ++ r0x7Chunk27 ++ r0x7Chunk28 ++ r0x7Chunk29 ++ r0x7Chunk30 ++
  r0x7Chunk31 ++ r0x7Chunk32 ++ r0x7Chunk33 ++ r0x7Chunk34 ++ r0x7Chunk35 ++ r0x7Chunk36 ++
  r0x7Chunk37 ++ r0x7Chunk38 ++ r0x7Chunk39 ++ r0x7Chunk40 ++ r0x7Chunk41 ++ r0x7Chunk42 ++
  r0x7Chunk43 ++ r0x7Chunk44 ++ r0x7Chunk45 ++ r0x7Chunk46 ++ r0x7Chunk47 ++ r0x7Chunk48 ++
  r0x7Chunk49 ++ r0x7Chunk50 ++ r0x7Chunk51 ++ r0x7Chunk52 ++ r0x7Chunk53 ++ r0x7Chunk54 ++
  r0x7Chunk55

theorem okr0x7 : validRow layer0 layer1 (3,3,5) r0x7 = true := by
  simp only [validRow, r0x7, removed_append,
    r0x7Chunk0_checked, r0x7Chunk1_checked, r0x7Chunk2_checked, r0x7Chunk3_checked,
    r0x7Chunk4_checked, r0x7Chunk5_checked, r0x7Chunk6_checked, r0x7Chunk7_checked,
    r0x7Chunk8_checked, r0x7Chunk9_checked, r0x7Chunk10_checked, r0x7Chunk11_checked,
    r0x7Chunk12_checked, r0x7Chunk13_checked, r0x7Chunk14_checked, r0x7Chunk15_checked,
    r0x7Chunk16_checked, r0x7Chunk17_checked, r0x7Chunk18_checked, r0x7Chunk19_checked,
    r0x7Chunk20_checked, r0x7Chunk21_checked, r0x7Chunk22_checked, r0x7Chunk23_checked,
    r0x7Chunk24_checked, r0x7Chunk25_checked, r0x7Chunk26_checked, r0x7Chunk27_checked,
    r0x7Chunk28_checked, r0x7Chunk29_checked, r0x7Chunk30_checked, r0x7Chunk31_checked,
    r0x7Chunk32_checked, r0x7Chunk33_checked, r0x7Chunk34_checked, r0x7Chunk35_checked,
    r0x7Chunk36_checked, r0x7Chunk37_checked, r0x7Chunk38_checked, r0x7Chunk39_checked,
    r0x7Chunk40_checked, r0x7Chunk41_checked, r0x7Chunk42_checked, r0x7Chunk43_checked,
    r0x7Chunk44_checked, r0x7Chunk45_checked, r0x7Chunk46_checked, r0x7Chunk47_checked,
    r0x7Chunk48_checked, r0x7Chunk49_checked, r0x7Chunk50_checked, r0x7Chunk51_checked,
    r0x7Chunk52_checked, r0x7Chunk53_checked, r0x7Chunk54_checked, r0x7Chunk55_checked]
  decide +kernel

end Sun273568.Prune29
