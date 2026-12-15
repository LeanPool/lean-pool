/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.Pieces

/-!
# Kernel certificate: Steps 50–75 of point run 3.
-/

@[expose] public section

namespace Fig8C

/-- Steps 50–75 of point run 3. -/
theorem point_piece_3_2 :
    run hd (fun _ => true) 25 pointBox3Part2 = some pointBox3Part3 := by
  decide +kernel

end Fig8C
