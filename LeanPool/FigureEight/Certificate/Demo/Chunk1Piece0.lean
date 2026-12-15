/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 0–20 of demo chunk 1.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of demo chunk 1. -/
theorem demo_piece_1_0 :
    runD hd 20 X1 DA1 DB1 DC1 = some (demoBoxMid1, demoCursorAMid1, demoCursorBMid1, demoCursorCMid1) := by
  decide +kernel

end Fig8C
