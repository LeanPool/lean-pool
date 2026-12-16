/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 10–20 of secant chunk 4.
-/

@[expose] public section

namespace Fig8C

/-- Steps 10–20 of secant chunk 4. -/
theorem secant_piece_4_1 :
    runS hd h2I chkFar 10 secantBox4Part1 secantMatrix4Part1 = some (secantBox4Part2, secantMatrix4Part2) :=
        by
  decide +kernel

end Fig8C
