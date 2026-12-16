/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 0–20 of demo chunk 6.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of demo chunk 6. -/
theorem demo_piece_6_0 :
    runD hd 20 X6 DA6 DB6 DC6 = some (demoBoxMid6, demoCursorAMid6, demoCursorBMid6, demoCursorCMid6) := by
  decide +kernel

end Fig8C
