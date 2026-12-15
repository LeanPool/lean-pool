/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantB

/-!
# Kernel certificate: Steps 10–20 of secant chunk 6.
-/

@[expose] public section

namespace Fig8C

/-- Steps 10–20 of secant chunk 6. -/
theorem secant_piece_6_1 :
    runS hd h2I chkFar 10 secantBox6Part1 secantMatrix6Part1 = some (secantBox6Part2, secantMatrix6Part2) :=
        by
  decide +kernel

end Fig8C
