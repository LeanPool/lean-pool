/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 20–40 of demo chunk 2.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of demo chunk 2. -/
theorem demo_piece_2_1 :
    runD hd 20 demoBoxMid2 demoCursorAMid2 demoCursorBMid2 demoCursorCMid2 = some (X3, DA3, DB3, DC3) := by
  decide +kernel

end Fig8C
