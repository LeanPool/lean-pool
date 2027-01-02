/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r1x2Batch0

/-! # Prune29r1x2 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r1x2` for the prune29r1x2 case. -/
noncomputable def r1x2 : List Cut :=
  r1x2Chunk0 ++ r1x2Chunk1 ++ r1x2Chunk2 ++ r1x2Chunk3

theorem okr1x2 : validRow layer1 layer2 (1,0,3) r1x2 = true := by
  simp only [validRow, r1x2, removed_append,
    r1x2Chunk0_checked, r1x2Chunk1_checked, r1x2Chunk2_checked, r1x2Chunk3_checked]
  decide +kernel

end Sun273568.Prune29
