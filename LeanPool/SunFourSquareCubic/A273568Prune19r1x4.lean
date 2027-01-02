/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r1x4Batch0

/-! # Prune19r1x4 -/

@[expose] public section

namespace Sun273568.Prune19


/-- Ordered certificate data `r1x4` for the prune19r1x4 case. -/
noncomputable def r1x4 : List Cut :=
  r1x4Chunk0 ++ r1x4Chunk1 ++ r1x4Chunk2 ++ r1x4Chunk3

theorem okr1x4 : validRow layer1 layer2 (2,1,4) r1x4 = true := by
  simp only [validRow, r1x4, removed_append,
    r1x4Chunk0_checked, r1x4Chunk1_checked, r1x4Chunk2_checked, r1x4Chunk3_checked]
  decide +kernel

end Sun273568.Prune19
