/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r1x10Batch0

/-! # Prune29r1x10 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r1x10` for the prune29r1x10 case. -/
noncomputable def r1x10 : List Cut :=
  r1x10Chunk0 ++ r1x10Chunk1 ++ r1x10Chunk2 ++ r1x10Chunk3

theorem okr1x10 : validRow layer1 layer2 (5,2,5) r1x10 = true := by
  simp only [validRow, r1x10, removed_append,
    r1x10Chunk0_checked, r1x10Chunk1_checked, r1x10Chunk2_checked, r1x10Chunk3_checked]
  decide +kernel

end Sun273568.Prune29
