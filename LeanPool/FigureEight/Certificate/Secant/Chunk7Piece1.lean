/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantB

/-!
# Kernel certificate: Steps 10–20 of secant chunk 7.
-/

@[expose] public section

namespace Fig8C

/-- Steps 10–20 of secant chunk 7. -/
theorem secant_piece_7_1 :
    runS hd h2I chkFar 10 secantBox7Part1 secantMatrix7Part1 = some (secantBox7Part2, secantMatrix7Part2) :=
        by
  decide +kernel

end Fig8C
