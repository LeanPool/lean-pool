/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Certificate.Composition
public import LeanPool.FigureEight.Certificate.Secant.Chunk0Piece0
public import LeanPool.FigureEight.Certificate.Secant.Chunk0Piece1
public import LeanPool.FigureEight.Certificate.Secant.Chunk0Piece2
public import LeanPool.FigureEight.Certificate.Secant.Chunk0Piece3
public import LeanPool.FigureEight.Certificate.Secant.Chunk1Piece0
public import LeanPool.FigureEight.Certificate.Secant.Chunk1Piece1
public import LeanPool.FigureEight.Certificate.Secant.Chunk1Piece2
public import LeanPool.FigureEight.Certificate.Secant.Chunk1Piece3
public import LeanPool.FigureEight.Certificate.Secant.Chunk2Piece0
public import LeanPool.FigureEight.Certificate.Secant.Chunk2Piece1
public import LeanPool.FigureEight.Certificate.Secant.Chunk2Piece2
public import LeanPool.FigureEight.Certificate.Secant.Chunk2Piece3
public import LeanPool.FigureEight.Certificate.Secant.Chunk3Piece0
public import LeanPool.FigureEight.Certificate.Secant.Chunk3Piece1
public import LeanPool.FigureEight.Certificate.Secant.Chunk3Piece2
public import LeanPool.FigureEight.Certificate.Secant.Chunk3Piece3
public import LeanPool.FigureEight.Certificate.Secant.Chunk4Piece0
public import LeanPool.FigureEight.Certificate.Secant.Chunk4Piece1
public import LeanPool.FigureEight.Certificate.Secant.Chunk4Piece2
public import LeanPool.FigureEight.Certificate.Secant.Chunk4Piece3
public import LeanPool.FigureEight.Certificate.Secant.Chunk5Piece0
public import LeanPool.FigureEight.Certificate.Secant.Chunk5Piece1
public import LeanPool.FigureEight.Certificate.Secant.Chunk5Piece2
public import LeanPool.FigureEight.Certificate.Secant.Chunk5Piece3
public import LeanPool.FigureEight.Certificate.Secant.Chunk6Piece0
public import LeanPool.FigureEight.Certificate.Secant.Chunk6Piece1
public import LeanPool.FigureEight.Certificate.Secant.Chunk6Piece2
public import LeanPool.FigureEight.Certificate.Secant.Chunk6Piece3
public import LeanPool.FigureEight.Certificate.Secant.Chunk7Piece0
public import LeanPool.FigureEight.Certificate.Secant.Chunk7Piece1
public import LeanPool.FigureEight.Certificate.Secant.Chunk7Piece2
public import LeanPool.FigureEight.Certificate.Secant.Chunk7Piece3
public import LeanPool.FigureEight.Certificate.Secant.Chunk8Piece0
public import LeanPool.FigureEight.Certificate.Secant.Chunk8Piece1
public import LeanPool.FigureEight.Certificate.Secant.Chunk8Piece2
public import LeanPool.FigureEight.Certificate.Secant.Chunk8Piece3
public import LeanPool.FigureEight.Certificate.Secant.Chunk9Piece0
public import LeanPool.FigureEight.Certificate.Secant.Chunk9Piece1
public import LeanPool.FigureEight.Certificate.Secant.Chunk9Piece2
public import LeanPool.FigureEight.Certificate.Secant.Chunk9Piece3
public import LeanPool.FigureEight.Certificate.Point.Run1Piece0
public import LeanPool.FigureEight.Certificate.Point.Run1Piece1
public import LeanPool.FigureEight.Certificate.Point.Run1Piece2
public import LeanPool.FigureEight.Certificate.Point.Run1Piece3
public import LeanPool.FigureEight.Certificate.Point.Run2Piece0
public import LeanPool.FigureEight.Certificate.Point.Run2Piece1
public import LeanPool.FigureEight.Certificate.Point.Run2Piece2
public import LeanPool.FigureEight.Certificate.Point.Run2Piece3
public import LeanPool.FigureEight.Certificate.Point.Run3Piece0
public import LeanPool.FigureEight.Certificate.Point.Run3Piece1
public import LeanPool.FigureEight.Certificate.Point.Run3Piece2
public import LeanPool.FigureEight.Certificate.Point.Run3Piece3
public import LeanPool.FigureEight.Certificate.Point.Run4Piece0
public import LeanPool.FigureEight.Certificate.Point.Run4Piece1
public import LeanPool.FigureEight.Certificate.Point.Run4Piece2
public import LeanPool.FigureEight.Certificate.Point.Run4Piece3

/-!
# The existence certificate

The ten secant chunks and the four point runs, glued from their kernel-checked pieces.
-/

@[expose] public section

namespace Fig8C

theorem cert_chunk_0 :
    runS hd h2I chkNear 40 X0 N0 = some (X1, N1) :=
  runS_trans (m := 10) (n := 30) secant_piece_0_0
    (runS_trans (m := 10) (n := 20) secant_piece_0_1
      (runS_trans (m := 10) (n := 10) secant_piece_0_2 secant_piece_0_3))

theorem cert_chunk_1 :
    runS hd h2I chkNear 40 X1 N1 = some (X2, N2) :=
  runS_trans (m := 10) (n := 30) secant_piece_1_0
    (runS_trans (m := 10) (n := 20) secant_piece_1_1
      (runS_trans (m := 10) (n := 10) secant_piece_1_2 secant_piece_1_3))

theorem cert_chunk_2 :
    runS hd h2I chkFar 40 X2 N2 = some (X3, N3) :=
  runS_trans (m := 10) (n := 30) secant_piece_2_0
    (runS_trans (m := 10) (n := 20) secant_piece_2_1
      (runS_trans (m := 10) (n := 10) secant_piece_2_2 secant_piece_2_3))

theorem cert_chunk_3 :
    runS hd h2I chkFar 40 X3 N3 = some (X4, N4) :=
  runS_trans (m := 10) (n := 30) secant_piece_3_0
    (runS_trans (m := 10) (n := 20) secant_piece_3_1
      (runS_trans (m := 10) (n := 10) secant_piece_3_2 secant_piece_3_3))

theorem cert_chunk_4 :
    runS hd h2I chkFar 40 X4 N4 = some (X5, N5) :=
  runS_trans (m := 10) (n := 30) secant_piece_4_0
    (runS_trans (m := 10) (n := 20) secant_piece_4_1
      (runS_trans (m := 10) (n := 10) secant_piece_4_2 secant_piece_4_3))

theorem cert_chunk_5 :
    runS hd h2I chkFar 40 X5 N5 = some (X6, N6) :=
  runS_trans (m := 10) (n := 30) secant_piece_5_0
    (runS_trans (m := 10) (n := 20) secant_piece_5_1
      (runS_trans (m := 10) (n := 10) secant_piece_5_2 secant_piece_5_3))

theorem cert_chunk_6 :
    runS hd h2I chkFar 40 X6 N6 = some (X7, N7) :=
  runS_trans (m := 10) (n := 30) secant_piece_6_0
    (runS_trans (m := 10) (n := 20) secant_piece_6_1
      (runS_trans (m := 10) (n := 10) secant_piece_6_2 secant_piece_6_3))

theorem cert_chunk_7 :
    runS hd h2I chkFar 40 X7 N7 = some (X8, N8) :=
  runS_trans (m := 10) (n := 30) secant_piece_7_0
    (runS_trans (m := 10) (n := 20) secant_piece_7_1
      (runS_trans (m := 10) (n := 10) secant_piece_7_2 secant_piece_7_3))

theorem cert_chunk_8 :
    runS hd h2I chkFar 40 X8 N8 = some (X9, N9) :=
  runS_trans (m := 10) (n := 30) secant_piece_8_0
    (runS_trans (m := 10) (n := 20) secant_piece_8_1
      (runS_trans (m := 10) (n := 10) secant_piece_8_2 secant_piece_8_3))

theorem cert_chunk_9 :
    runS hd h2I chkFar 40 X9 N9 = some (X10, N10) :=
  runS_trans (m := 10) (n := 30) secant_piece_9_0
    (runS_trans (m := 10) (n := 20) secant_piece_9_1
      (runS_trans (m := 10) (n := 10) secant_piece_9_2 secant_piece_9_3))

theorem cert_point_1 :
    run hd (fun _ => true) 100 Xpt = some Ph1 :=
  run_trans (m := 25) (n := 75) point_piece_1_0
    (run_trans (m := 25) (n := 50) point_piece_1_1
      (run_trans (m := 25) (n := 25) point_piece_1_2 point_piece_1_3))

theorem cert_point_2 :
    run hd (fun _ => true) 100 Ph1 = some Ppt1 :=
  run_trans (m := 25) (n := 75) point_piece_2_0
    (run_trans (m := 25) (n := 50) point_piece_2_1
      (run_trans (m := 25) (n := 25) point_piece_2_2 point_piece_2_3))

theorem cert_point_3 :
    run hd (fun _ => true) 100 Ppt1 = some Ph2 :=
  run_trans (m := 25) (n := 75) point_piece_3_0
    (run_trans (m := 25) (n := 50) point_piece_3_1
      (run_trans (m := 25) (n := 25) point_piece_3_2 point_piece_3_3))

theorem cert_point_4 :
    run hd (fun _ => true) 100 Ph2 = some Ppt2 :=
  run_trans (m := 25) (n := 75) point_piece_4_0
    (run_trans (m := 25) (n := 50) point_piece_4_1
      (run_trans (m := 25) (n := 25) point_piece_4_2 point_piece_4_3))

end Fig8C
