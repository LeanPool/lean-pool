/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 0–20 of demo chunk 7.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of demo chunk 7. -/
theorem demo_piece_7_0 :
    runD hd 20 X7 DA7 DB7 DC7 = some (demoBoxMid7, demoCursorAMid7, demoCursorBMid7, demoCursorCMid7) := by
  decide +kernel

end Fig8C
