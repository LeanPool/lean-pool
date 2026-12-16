/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.DemoPieces

/-!
# Kernel certificate: Rotation by 200 base angles, block 3.
-/

@[expose] public section

namespace Fig8C

/-- Rotation by 200 base angles, block 3. -/
theorem rotation_piece_3 :
    rotN baseA 200 rotationPower3 = rotationPower4 := by
  decide +kernel

end Fig8C
