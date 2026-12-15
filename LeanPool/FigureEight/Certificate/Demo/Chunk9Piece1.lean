/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Steps 20–40 of demo chunk 9.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of demo chunk 9. -/
theorem demo_piece_9_1 :
    runD hd 20 demoBoxMid9 demoCursorAMid9 demoCursorBMid9 demoCursorCMid9 = some (X10, DA10, DB10, DC10) :=
        by
  decide +kernel

end Fig8C
