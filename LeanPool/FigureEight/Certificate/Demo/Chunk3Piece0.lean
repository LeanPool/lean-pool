/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 0–20 of demo chunk 3.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of demo chunk 3. -/
theorem demo_piece_3_0 :
    runD hd 20 X3 DA3 DB3 DC3 = some (demoBoxMid3, demoCursorAMid3, demoCursorBMid3, demoCursorCMid3) := by
  decide +kernel

end Fig8C
