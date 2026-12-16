/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.SecantA

/-!
# Kernel certificate: Steps 20–30 of secant chunk 3.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–30 of secant chunk 3. -/
theorem secant_piece_3_2 :
    runS hd h2I chkFar 10 secantBox3Part2 secantMatrix3Part2 = some (secantBox3Part3, secantMatrix3Part3) :=
        by
  decide +kernel

end Fig8C
