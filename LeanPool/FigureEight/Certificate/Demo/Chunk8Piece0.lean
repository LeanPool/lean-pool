/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 0–20 of demo chunk 8.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of demo chunk 8. -/
theorem demo_piece_8_0 :
    runD hd 20 X8 DA8 DB8 DC8 = some (demoBoxMid8, demoCursorAMid8, demoCursorBMid8, demoCursorCMid8) := by
  decide +kernel

end Fig8C
