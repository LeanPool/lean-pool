/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 0–20 of demo chunk 4.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of demo chunk 4. -/
theorem demo_piece_4_0 :
    runD hd 20 X4 DA4 DB4 DC4 = some (demoBoxMid4, demoCursorAMid4, demoCursorBMid4, demoCursorCMid4) := by
  decide +kernel

end Fig8C
