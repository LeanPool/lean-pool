/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 0–20 of demo chunk 5.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of demo chunk 5. -/
theorem demo_piece_5_0 :
    runD hd 20 X5 DA5 DB5 DC5 = some (demoBoxMid5, demoCursorAMid5, demoCursorBMid5, demoCursorCMid5) := by
  decide +kernel

end Fig8C
