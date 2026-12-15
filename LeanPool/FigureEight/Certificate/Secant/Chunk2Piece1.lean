/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 10–20 of secant chunk 2.
-/

@[expose] public section

namespace Fig8C

/-- Steps 10–20 of secant chunk 2. -/
theorem secant_piece_2_1 :
    runS hd h2I chkFar 10 secantBox2Part1 secantMatrix2Part1 = some (secantBox2Part2, secantMatrix2Part2) :=
        by
  decide +kernel

end Fig8C
