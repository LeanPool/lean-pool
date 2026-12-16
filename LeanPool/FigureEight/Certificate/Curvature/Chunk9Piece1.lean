/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.Pieces
public import LeanPool.FigureEight.Curvature

/-!
# Kernel certificate: Steps 20–40 of curvature chunk 9.
-/

@[expose] public section

namespace Fig8C

/-- Steps 20–40 of curvature chunk 9. -/
theorem curvature_piece_9_1 :
    run hd chkCurvFar 20 curvatureBoxMid9 = some X10 := by
  decide +kernel

end Fig8C
