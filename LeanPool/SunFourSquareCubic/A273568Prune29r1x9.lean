/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r1x9Batch0

/-! # Prune29r1x9 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r1x9` for the prune29r1x9 case. -/
noncomputable def r1x9 : List Cut :=
  r1x9Chunk0 ++ r1x9Chunk1 ++ r1x9Chunk2 ++ r1x9Chunk3

theorem okr1x9 : validRow layer1 layer2 (4,1,2) r1x9 = true := by
  simp only [validRow, r1x9, removed_append,
    r1x9Chunk0_checked, r1x9Chunk1_checked, r1x9Chunk2_checked, r1x9Chunk3_checked]
  decide +kernel

end Sun273568.Prune29
