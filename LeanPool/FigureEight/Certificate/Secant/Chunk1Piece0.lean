/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 0–10 of secant chunk 1.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–10 of secant chunk 1. -/
theorem secant_piece_1_0 :
    runS hd h2I chkNear 10 X1 N1 = some (secantBox1Part1, secantMatrix1Part1) := by
  decide +kernel

end Fig8C
