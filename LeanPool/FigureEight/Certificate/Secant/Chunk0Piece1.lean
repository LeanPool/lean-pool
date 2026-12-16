/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 10–20 of secant chunk 0.
-/

@[expose] public section

namespace Fig8C

/-- Steps 10–20 of secant chunk 0. -/
theorem secant_piece_0_1 :
    runS hd h2I chkNear 10 secantBox0Part1 secantMatrix0Part1 = some (secantBox0Part2,
        secantMatrix0Part2) := by
  decide +kernel

end Fig8C
