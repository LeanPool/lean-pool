/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.Pieces

/-!
# Kernel certificate: Steps 50–75 of point run 4.
-/

@[expose] public section

namespace Fig8C

/-- Steps 50–75 of point run 4. -/
theorem point_piece_4_2 :
    run hd (fun _ => true) 25 pointBox4Part2 = some pointBox4Part3 := by
  decide +kernel

end Fig8C
