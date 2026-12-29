/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r1x6Batch0

/-! # Prune29r1x6 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r1x6` for the prune29r1x6 case. -/
noncomputable def r1x6 : List Cut :=
  r1x6Chunk0 ++ r1x6Chunk1 ++ r1x6Chunk2 ++ r1x6Chunk3

theorem okr1x6 : validRow layer1 layer2 (3,0,1) r1x6 = true := by
  simp only [validRow, r1x6, removed_append,
    r1x6Chunk0_checked, r1x6Chunk1_checked, r1x6Chunk2_checked, r1x6Chunk3_checked]
  decide +kernel

end Sun273568.Prune29
