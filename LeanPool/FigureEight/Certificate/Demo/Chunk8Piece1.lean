/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 20–40 of demo chunk 8.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of demo chunk 8. -/
theorem demo_piece_8_1 :
    runD hd 20 demoBoxMid8 demoCursorAMid8 demoCursorBMid8 demoCursorCMid8 = some (X9, DA9, DB9, DC9) := by
  decide +kernel

end Fig8C
