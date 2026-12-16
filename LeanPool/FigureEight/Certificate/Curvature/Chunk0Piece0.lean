/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data.Pieces
public import LeanPool.FigureEight.Curvature

/-!
# Kernel certificate: Steps 0–20 of curvature chunk 0.
-/

@[expose] public section

namespace Fig8C

/-- Steps 0–20 of curvature chunk 0. -/
theorem curvature_piece_0_0 :
    run hd chkCurvBase 20 X0 = some curvatureBoxMid0 := by
  decide +kernel

end Fig8C
