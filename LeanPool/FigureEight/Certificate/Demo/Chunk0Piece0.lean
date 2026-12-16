/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 0–20 of demo chunk 0.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of demo chunk 0. -/
theorem demo_piece_0_0 :
    runD hd 20 X0 A0 initialCursorB initialCursorC = some (demoBoxMid0, demoCursorAMid0, demoCursorBMid0,
        demoCursorCMid0) := by
  decide +kernel

end Fig8C
