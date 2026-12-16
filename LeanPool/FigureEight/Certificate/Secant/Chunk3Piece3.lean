/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 30–40 of secant chunk 3.
-/

@[expose] public section

namespace Fig8C

/-- Steps 30–40 of secant chunk 3. -/
theorem secant_piece_3_3 :
    runS hd h2I chkFar 10 secantBox3Part3 secantMatrix3Part3 = some (X4, N4) := by
  decide +kernel

end Fig8C
