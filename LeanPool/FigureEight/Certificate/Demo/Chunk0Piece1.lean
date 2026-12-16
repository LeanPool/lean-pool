/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 20–40 of demo chunk 0.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of demo chunk 0. -/
theorem demo_piece_0_1 :
    runD hd 20 demoBoxMid0 demoCursorAMid0 demoCursorBMid0 demoCursorCMid0 = some (X1, DA1, DB1, DC1) := by
  decide +kernel

end Fig8C
