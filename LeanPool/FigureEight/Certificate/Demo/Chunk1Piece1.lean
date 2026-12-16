/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 20–40 of demo chunk 1.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of demo chunk 1. -/
theorem demo_piece_1_1 :
    runD hd 20 demoBoxMid1 demoCursorAMid1 demoCursorBMid1 demoCursorCMid1 = some (X2, DA2, DB2, DC2) := by
  decide +kernel

end Fig8C
