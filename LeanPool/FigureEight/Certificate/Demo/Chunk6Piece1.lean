/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 20–40 of demo chunk 6.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of demo chunk 6. -/
theorem demo_piece_6_1 :
    runD hd 20 demoBoxMid6 demoCursorAMid6 demoCursorBMid6 demoCursorCMid6 = some (X7, DA7, DB7, DC7) := by
  decide +kernel

end Fig8C
