/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch0
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch1
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch2
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch3
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch4
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch5
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch6
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch7
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch8
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch9
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch10
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch11
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch12
public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch13

/-! # Prune29r0x5 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x5` for the prune29r0x5 case. -/
noncomputable def r0x5 : List Cut :=
  r0x5Chunk0 ++ r0x5Chunk1 ++ r0x5Chunk2 ++ r0x5Chunk3 ++ r0x5Chunk4 ++ r0x5Chunk5 ++ r0x5Chunk6
  ++ r0x5Chunk7 ++ r0x5Chunk8 ++ r0x5Chunk9 ++ r0x5Chunk10 ++ r0x5Chunk11 ++ r0x5Chunk12 ++
  r0x5Chunk13 ++ r0x5Chunk14 ++ r0x5Chunk15 ++ r0x5Chunk16 ++ r0x5Chunk17 ++ r0x5Chunk18 ++
  r0x5Chunk19 ++ r0x5Chunk20 ++ r0x5Chunk21 ++ r0x5Chunk22 ++ r0x5Chunk23 ++ r0x5Chunk24 ++
  r0x5Chunk25 ++ r0x5Chunk26 ++ r0x5Chunk27 ++ r0x5Chunk28 ++ r0x5Chunk29 ++ r0x5Chunk30 ++
  r0x5Chunk31 ++ r0x5Chunk32 ++ r0x5Chunk33 ++ r0x5Chunk34 ++ r0x5Chunk35 ++ r0x5Chunk36 ++
  r0x5Chunk37 ++ r0x5Chunk38 ++ r0x5Chunk39 ++ r0x5Chunk40 ++ r0x5Chunk41 ++ r0x5Chunk42 ++
  r0x5Chunk43 ++ r0x5Chunk44 ++ r0x5Chunk45 ++ r0x5Chunk46 ++ r0x5Chunk47 ++ r0x5Chunk48 ++
  r0x5Chunk49 ++ r0x5Chunk50 ++ r0x5Chunk51 ++ r0x5Chunk52 ++ r0x5Chunk53 ++ r0x5Chunk54 ++
  r0x5Chunk55 ++ r0x5Chunk56 ++ r0x5Chunk57 ++ r0x5Chunk58 ++ r0x5Chunk59 ++ r0x5Chunk60 ++
  r0x5Chunk61 ++ r0x5Chunk62 ++ r0x5Chunk63 ++ r0x5Chunk64 ++ r0x5Chunk65 ++ r0x5Chunk66 ++
  r0x5Chunk67 ++ r0x5Chunk68

theorem okr0x5 : validRow layer0 layer1 (2,5,5) r0x5 = true := by
  simp only [validRow, r0x5, removed_append,
    r0x5Chunk0_checked, r0x5Chunk1_checked, r0x5Chunk2_checked, r0x5Chunk3_checked,
    r0x5Chunk4_checked, r0x5Chunk5_checked, r0x5Chunk6_checked, r0x5Chunk7_checked,
    r0x5Chunk8_checked, r0x5Chunk9_checked, r0x5Chunk10_checked, r0x5Chunk11_checked,
    r0x5Chunk12_checked, r0x5Chunk13_checked, r0x5Chunk14_checked, r0x5Chunk15_checked,
    r0x5Chunk16_checked, r0x5Chunk17_checked, r0x5Chunk18_checked, r0x5Chunk19_checked,
    r0x5Chunk20_checked, r0x5Chunk21_checked, r0x5Chunk22_checked, r0x5Chunk23_checked,
    r0x5Chunk24_checked, r0x5Chunk25_checked, r0x5Chunk26_checked, r0x5Chunk27_checked,
    r0x5Chunk28_checked, r0x5Chunk29_checked, r0x5Chunk30_checked, r0x5Chunk31_checked,
    r0x5Chunk32_checked, r0x5Chunk33_checked, r0x5Chunk34_checked, r0x5Chunk35_checked,
    r0x5Chunk36_checked, r0x5Chunk37_checked, r0x5Chunk38_checked, r0x5Chunk39_checked,
    r0x5Chunk40_checked, r0x5Chunk41_checked, r0x5Chunk42_checked, r0x5Chunk43_checked,
    r0x5Chunk44_checked, r0x5Chunk45_checked, r0x5Chunk46_checked, r0x5Chunk47_checked,
    r0x5Chunk48_checked, r0x5Chunk49_checked, r0x5Chunk50_checked, r0x5Chunk51_checked,
    r0x5Chunk52_checked, r0x5Chunk53_checked, r0x5Chunk54_checked, r0x5Chunk55_checked,
    r0x5Chunk56_checked, r0x5Chunk57_checked, r0x5Chunk58_checked, r0x5Chunk59_checked,
    r0x5Chunk60_checked, r0x5Chunk61_checked, r0x5Chunk62_checked, r0x5Chunk63_checked,
    r0x5Chunk64_checked, r0x5Chunk65_checked, r0x5Chunk66_checked, r0x5Chunk67_checked,
    r0x5Chunk68_checked]
  decide +kernel

end Sun273568.Prune29
