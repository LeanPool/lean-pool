/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.Pieces
public import LeanPool.FigureEight.Curvature

/-!
# Kernel certificate: Steps 0–20 of curvature chunk 7.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of curvature chunk 7. -/
theorem curvature_piece_7_0 :
    run hd chkCurvFar 20 X7 = some curvatureBoxMid7 := by
  decide +kernel

end Fig8C
