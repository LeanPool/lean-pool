/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r1x11Batch0

/-! # Prune29r1x11 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r1x11` for the prune29r1x11 case. -/
noncomputable def r1x11 : List Cut :=
  r1x11Chunk0 ++ r1x11Chunk1 ++ r1x11Chunk2

theorem okr1x11 : validRow layer1 layer2 (5,3,3) r1x11 = true := by
  simp only [validRow, r1x11, removed_append,
    r1x11Chunk0_checked, r1x11Chunk1_checked, r1x11Chunk2_checked]
  decide +kernel

end Sun273568.Prune29
