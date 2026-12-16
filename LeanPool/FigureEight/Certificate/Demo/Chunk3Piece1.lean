/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 20–40 of demo chunk 3.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of demo chunk 3. -/
theorem demo_piece_3_1 :
    runD hd 20 demoBoxMid3 demoCursorAMid3 demoCursorBMid3 demoCursorCMid3 = some (X4, DA4, DB4, DC4) := by
  decide +kernel

end Fig8C
