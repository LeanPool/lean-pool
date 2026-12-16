/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.Pieces
public import LeanPool.FigureEight.Curvature

/-!
# Kernel certificate: Steps 0–20 of curvature chunk 9.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of curvature chunk 9. -/
theorem curvature_piece_9_0 :
    run hd chkCurvFar 20 X9 = some curvatureBoxMid9 := by
  decide +kernel

end Fig8C
