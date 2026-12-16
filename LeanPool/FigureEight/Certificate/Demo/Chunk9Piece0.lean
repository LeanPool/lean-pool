/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 0–20 of demo chunk 9.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of demo chunk 9. -/
theorem demo_piece_9_0 :
    runD hd 20 X9 DA9 DB9 DC9 = some (demoBoxMid9, demoCursorAMid9, demoCursorBMid9, demoCursorCMid9) := by
  decide +kernel

end Fig8C
