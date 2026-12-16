/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 0–20 of demo chunk 2.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of demo chunk 2. -/
theorem demo_piece_2_0 :
    runD hd 20 X2 DA2 DB2 DC2 = some (demoBoxMid2, demoCursorAMid2, demoCursorBMid2, demoCursorCMid2) := by
  decide +kernel

end Fig8C
