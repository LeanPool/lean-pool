/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: The last 199 rotations of the initial cursor `B0`.
-/

@[expose] public section

namespace Fig8C

/-- The last 199 rotations of the initial cursor `B0`. -/
theorem rotation_piece_B :
    rotN baseA 199 rotationPower7 = initialCursorB := by
  decide +kernel

end Fig8C
