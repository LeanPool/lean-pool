/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 30–40 of secant chunk 1.
-/

@[expose] public section

namespace Fig8C

/-- Steps 30–40 of secant chunk 1. -/
theorem secant_piece_1_3 :
    runS hd h2I chkNear 10 secantBox1Part3 secantMatrix1Part3 = some (X2, N2) := by
  decide +kernel

end Fig8C
