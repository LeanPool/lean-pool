/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantB

/-!
# Kernel certificate: Steps 20–30 of secant chunk 7.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–30 of secant chunk 7. -/
theorem secant_piece_7_2 :
    runS hd h2I chkFar 10 secantBox7Part2 secantMatrix7Part2 = some (secantBox7Part3, secantMatrix7Part3) :=
        by
  decide +kernel

end Fig8C
