/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Certificate.Composition
public import LeanPool.FigureEight.Certificate.Curvature.Chunk0Piece0
public import LeanPool.FigureEight.Certificate.Curvature.Chunk0Piece1
public import LeanPool.FigureEight.Certificate.Curvature.Chunk1Piece0
public import LeanPool.FigureEight.Certificate.Curvature.Chunk1Piece1
public import LeanPool.FigureEight.Certificate.Curvature.Chunk2Piece0
public import LeanPool.FigureEight.Certificate.Curvature.Chunk2Piece1
public import LeanPool.FigureEight.Certificate.Curvature.Chunk3Piece0
public import LeanPool.FigureEight.Certificate.Curvature.Chunk3Piece1
public import LeanPool.FigureEight.Certificate.Curvature.Chunk4Piece0
public import LeanPool.FigureEight.Certificate.Curvature.Chunk4Piece1
public import LeanPool.FigureEight.Certificate.Curvature.Chunk5Piece0
public import LeanPool.FigureEight.Certificate.Curvature.Chunk5Piece1
public import LeanPool.FigureEight.Certificate.Curvature.Chunk6Piece0
public import LeanPool.FigureEight.Certificate.Curvature.Chunk6Piece1
public import LeanPool.FigureEight.Certificate.Curvature.Chunk7Piece0
public import LeanPool.FigureEight.Certificate.Curvature.Chunk7Piece1
public import LeanPool.FigureEight.Certificate.Curvature.Chunk8Piece0
public import LeanPool.FigureEight.Certificate.Curvature.Chunk8Piece1
public import LeanPool.FigureEight.Certificate.Curvature.Chunk9Piece0
public import LeanPool.FigureEight.Certificate.Curvature.Chunk9Piece1

/-!
# The curvature certificate

The ten curvature chunks, glued from their kernel-checked pieces.
-/

@[expose] public section

namespace Fig8C

theorem curv_chunk_0 :
    run hd chkCurvBase 40 X0 = some X1 :=
  run_trans (m := 20) (n := 20) curvature_piece_0_0 curvature_piece_0_1

theorem curv_chunk_1 :
    run hd chkCurvBase 40 X1 = some X2 :=
  run_trans (m := 20) (n := 20) curvature_piece_1_0 curvature_piece_1_1

theorem curv_chunk_2 :
    run hd chkCurvFar 40 X2 = some X3 :=
  run_trans (m := 20) (n := 20) curvature_piece_2_0 curvature_piece_2_1

theorem curv_chunk_3 :
    run hd chkCurvFar 40 X3 = some X4 :=
  run_trans (m := 20) (n := 20) curvature_piece_3_0 curvature_piece_3_1

theorem curv_chunk_4 :
    run hd chkCurvFar 40 X4 = some X5 :=
  run_trans (m := 20) (n := 20) curvature_piece_4_0 curvature_piece_4_1

theorem curv_chunk_5 :
    run hd chkCurvFar 40 X5 = some X6 :=
  run_trans (m := 20) (n := 20) curvature_piece_5_0 curvature_piece_5_1

theorem curv_chunk_6 :
    run hd chkCurvFar 40 X6 = some X7 :=
  run_trans (m := 20) (n := 20) curvature_piece_6_0 curvature_piece_6_1

theorem curv_chunk_7 :
    run hd chkCurvFar 40 X7 = some X8 :=
  run_trans (m := 20) (n := 20) curvature_piece_7_0 curvature_piece_7_1

theorem curv_chunk_8 :
    run hd chkCurvFar 40 X8 = some X9 :=
  run_trans (m := 20) (n := 20) curvature_piece_8_0 curvature_piece_8_1

theorem curv_chunk_9 :
    run hd chkCurvFar 40 X9 = some X10 :=
  run_trans (m := 20) (n := 20) curvature_piece_9_0 curvature_piece_9_1

end Fig8C
