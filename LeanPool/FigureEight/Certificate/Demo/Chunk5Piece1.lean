/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 20–40 of demo chunk 5.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of demo chunk 5. -/
theorem demo_piece_5_1 :
    runD hd 20 demoBoxMid5 demoCursorAMid5 demoCursorBMid5 demoCursorCMid5 = some (X6, DA6, DB6, DC6) := by
  decide +kernel

end Fig8C
