/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.Pieces

/-!
# Kernel certificate: Steps 75–100 of point run 3.
-/

@[expose] public section

namespace Fig8C

/-- Steps 75–100 of point run 3. -/
theorem point_piece_3_3 :
    run hd (fun _ => true) 25 pointBox3Part3 = some Ph2 := by
  decide +kernel

end Fig8C
