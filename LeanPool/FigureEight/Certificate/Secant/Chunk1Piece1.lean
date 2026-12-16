/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 10–20 of secant chunk 1.
-/

@[expose] public section

namespace Fig8C

/-- Steps 10–20 of secant chunk 1. -/
theorem secant_piece_1_1 :
    runS hd h2I chkNear 10 secantBox1Part1 secantMatrix1Part1 = some (secantBox1Part2,
        secantMatrix1Part2) := by
  decide +kernel

end Fig8C
