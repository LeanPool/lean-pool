/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantB

/-!
# Kernel certificate: Steps 10–20 of secant chunk 9.
-/

@[expose] public section

namespace Fig8C

/-- Steps 10–20 of secant chunk 9. -/
theorem secant_piece_9_1 :
    runS hd h2I chkFar 10 secantBox9Part1 secantMatrix9Part1 = some (secantBox9Part2, secantMatrix9Part2) :=
        by
  decide +kernel

end Fig8C
