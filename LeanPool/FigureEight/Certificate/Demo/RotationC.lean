/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: The last 201 rotations of the initial cursor `C0`.
-/

@[expose] public section

namespace Fig8C

/-- The last 201 rotations of the initial cursor `C0`. -/
theorem rotation_piece_C :
    rotN baseA 201 rotationPower7 = initialCursorC := by
  decide +kernel

end Fig8C
