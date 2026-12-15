/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 20–40 of demo chunk 4.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of demo chunk 4. -/
theorem demo_piece_4_1 :
    runD hd 20 demoBoxMid4 demoCursorAMid4 demoCursorBMid4 demoCursorCMid4 = some (X5, DA5, DB5, DC5) := by
  decide +kernel

end Fig8C
