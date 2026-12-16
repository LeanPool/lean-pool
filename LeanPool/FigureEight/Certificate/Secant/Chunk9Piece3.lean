/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantB

/-!
# Kernel certificate: Steps 30–40 of secant chunk 9.
-/

@[expose] public section

namespace Fig8C

/-- Steps 30–40 of secant chunk 9. -/
theorem secant_piece_9_3 :
    runS hd h2I chkFar 10 secantBox9Part3 secantMatrix9Part3 = some (X10, N10) := by
  decide +kernel

end Fig8C
