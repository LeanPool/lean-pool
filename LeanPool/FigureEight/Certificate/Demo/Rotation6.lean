/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Rotation by 200 base angles, block 6.
-/

@[expose] public section

namespace Fig8C

/-- Rotation by 200 base angles, block 6. -/
theorem rotation_piece_6 :
    rotN baseA 200 rotationPower6 = rotationPower7 := by
  decide +kernel

end Fig8C
