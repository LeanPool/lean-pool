/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 0–10 of secant chunk 0.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–10 of secant chunk 0. -/
theorem secant_piece_0_0 :
    runS hd h2I chkNear 10 X0 N0 = some (secantBox0Part1, secantMatrix0Part1) := by
  decide +kernel

end Fig8C
