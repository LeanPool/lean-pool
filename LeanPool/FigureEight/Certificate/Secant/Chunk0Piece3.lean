/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 30–40 of secant chunk 0.
-/

@[expose] public section

namespace Fig8C

/-- Steps 30–40 of secant chunk 0. -/
theorem secant_piece_0_3 :
    runS hd h2I chkNear 10 secantBox0Part3 secantMatrix0Part3 = some (X1, N1) := by
  decide +kernel

end Fig8C
