/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 20–40 of demo chunk 7.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of demo chunk 7. -/
theorem demo_piece_7_1 :
    runD hd 20 demoBoxMid7 demoCursorAMid7 demoCursorBMid7 demoCursorCMid7 = some (X8, DA8, DB8, DC8) := by
  decide +kernel

end Fig8C
