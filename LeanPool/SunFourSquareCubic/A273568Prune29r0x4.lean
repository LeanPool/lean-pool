/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch9
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch10
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch11

/-! # Prune29r0x4 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x4` for the prune29r0x4 case. -/
noncomputable def r0x4 : List Cut :=
  r0x4Chunk0 ++ r0x4Chunk1 ++ r0x4Chunk2 ++ r0x4Chunk3 ++ r0x4Chunk4 ++ r0x4Chunk5 ++ r0x4Chunk6
  ++ r0x4Chunk7 ++ r0x4Chunk8 ++ r0x4Chunk9 ++ r0x4Chunk10 ++ r0x4Chunk11 ++ r0x4Chunk12 ++
  r0x4Chunk13 ++ r0x4Chunk14 ++ r0x4Chunk15 ++ r0x4Chunk16 ++ r0x4Chunk17 ++ r0x4Chunk18 ++
  r0x4Chunk19 ++ r0x4Chunk20 ++ r0x4Chunk21 ++ r0x4Chunk22 ++ r0x4Chunk23 ++ r0x4Chunk24 ++
  r0x4Chunk25 ++ r0x4Chunk26 ++ r0x4Chunk27 ++ r0x4Chunk28 ++ r0x4Chunk29 ++ r0x4Chunk30 ++
  r0x4Chunk31 ++ r0x4Chunk32 ++ r0x4Chunk33 ++ r0x4Chunk34 ++ r0x4Chunk35 ++ r0x4Chunk36 ++
  r0x4Chunk37 ++ r0x4Chunk38 ++ r0x4Chunk39 ++ r0x4Chunk40 ++ r0x4Chunk41 ++ r0x4Chunk42 ++
  r0x4Chunk43 ++ r0x4Chunk44 ++ r0x4Chunk45 ++ r0x4Chunk46 ++ r0x4Chunk47 ++ r0x4Chunk48 ++
  r0x4Chunk49 ++ r0x4Chunk50 ++ r0x4Chunk51 ++ r0x4Chunk52 ++ r0x4Chunk53 ++ r0x4Chunk54 ++
  r0x4Chunk55 ++ r0x4Chunk56

theorem okr0x4 : validRow layer0 layer1 (2,1,4) r0x4 = true := by
  simp only [validRow, r0x4, removed_append,
    r0x4Chunk0_checked, r0x4Chunk1_checked, r0x4Chunk2_checked, r0x4Chunk3_checked,
    r0x4Chunk4_checked, r0x4Chunk5_checked, r0x4Chunk6_checked, r0x4Chunk7_checked,
    r0x4Chunk8_checked, r0x4Chunk9_checked, r0x4Chunk10_checked, r0x4Chunk11_checked,
    r0x4Chunk12_checked, r0x4Chunk13_checked, r0x4Chunk14_checked, r0x4Chunk15_checked,
    r0x4Chunk16_checked, r0x4Chunk17_checked, r0x4Chunk18_checked, r0x4Chunk19_checked,
    r0x4Chunk20_checked, r0x4Chunk21_checked, r0x4Chunk22_checked, r0x4Chunk23_checked,
    r0x4Chunk24_checked, r0x4Chunk25_checked, r0x4Chunk26_checked, r0x4Chunk27_checked,
    r0x4Chunk28_checked, r0x4Chunk29_checked, r0x4Chunk30_checked, r0x4Chunk31_checked,
    r0x4Chunk32_checked, r0x4Chunk33_checked, r0x4Chunk34_checked, r0x4Chunk35_checked,
    r0x4Chunk36_checked, r0x4Chunk37_checked, r0x4Chunk38_checked, r0x4Chunk39_checked,
    r0x4Chunk40_checked, r0x4Chunk41_checked, r0x4Chunk42_checked, r0x4Chunk43_checked,
    r0x4Chunk44_checked, r0x4Chunk45_checked, r0x4Chunk46_checked, r0x4Chunk47_checked,
    r0x4Chunk48_checked, r0x4Chunk49_checked, r0x4Chunk50_checked, r0x4Chunk51_checked,
    r0x4Chunk52_checked, r0x4Chunk53_checked, r0x4Chunk54_checked, r0x4Chunk55_checked,
    r0x4Chunk56_checked]
  decide +kernel

end Sun273568.Prune29
