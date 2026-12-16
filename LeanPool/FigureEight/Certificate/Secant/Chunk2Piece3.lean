/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 30–40 of secant chunk 2.
-/

@[expose] public section

namespace Fig8C

/-- Steps 30–40 of secant chunk 2. -/
theorem secant_piece_2_3 :
    runS hd h2I chkFar 10 secantBox2Part3 secantMatrix2Part3 = some (X3, N3) := by
  decide +kernel

end Fig8C
