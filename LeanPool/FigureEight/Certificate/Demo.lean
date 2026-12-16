/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Certificate.DemoComposition
public import LeanPool.FigureEight.Certificate.Demo.Rotation0
public import LeanPool.FigureEight.Certificate.Demo.Rotation1
public import LeanPool.FigureEight.Certificate.Demo.Rotation2
public import LeanPool.FigureEight.Certificate.Demo.Rotation3
public import LeanPool.FigureEight.Certificate.Demo.Rotation4
public import LeanPool.FigureEight.Certificate.Demo.Rotation5
public import LeanPool.FigureEight.Certificate.Demo.Rotation6
public import LeanPool.FigureEight.Certificate.Demo.RotationB
public import LeanPool.FigureEight.Certificate.Demo.RotationC
public import LeanPool.FigureEight.Certificate.Demo.Chunk0Piece0
public import LeanPool.FigureEight.Certificate.Demo.Chunk0Piece1
public import LeanPool.FigureEight.Certificate.Demo.Chunk1Piece0
public import LeanPool.FigureEight.Certificate.Demo.Chunk1Piece1
public import LeanPool.FigureEight.Certificate.Demo.Chunk2Piece0
public import LeanPool.FigureEight.Certificate.Demo.Chunk2Piece1
public import LeanPool.FigureEight.Certificate.Demo.Chunk3Piece0
public import LeanPool.FigureEight.Certificate.Demo.Chunk3Piece1
public import LeanPool.FigureEight.Certificate.Demo.Chunk4Piece0
public import LeanPool.FigureEight.Certificate.Demo.Chunk4Piece1
public import LeanPool.FigureEight.Certificate.Demo.Chunk5Piece0
public import LeanPool.FigureEight.Certificate.Demo.Chunk5Piece1
public import LeanPool.FigureEight.Certificate.Demo.Chunk6Piece0
public import LeanPool.FigureEight.Certificate.Demo.Chunk6Piece1
public import LeanPool.FigureEight.Certificate.Demo.Chunk7Piece0
public import LeanPool.FigureEight.Certificate.Demo.Chunk7Piece1
public import LeanPool.FigureEight.Certificate.Demo.Chunk8Piece0
public import LeanPool.FigureEight.Certificate.Demo.Chunk8Piece1
public import LeanPool.FigureEight.Certificate.Demo.Chunk9Piece0
public import LeanPool.FigureEight.Certificate.Demo.Chunk9Piece1

/-!
# The demo-comparison certificate

The ten demo chunks, glued from their kernel-checked pieces.
-/

@[expose] public section

namespace Fig8C

/-- The initial cursor `B0`, evaluated. -/
theorem B0_eq : B0 = initialCursorB :=
  rotN_trans (m := 1400) (n := 199) (rotN_trans (m := 1200) (n := 200) (rotN_trans (m := 1000) (n :=
      200) (rotN_trans (m := 800) (n := 200) (rotN_trans (m := 600) (n := 200) (rotN_trans (m :=
      400) (n := 200) (rotN_trans (m := 200) (n := 200) rotation_piece_0 rotation_piece_1)
      rotation_piece_2) rotation_piece_3) rotation_piece_4) rotation_piece_5) rotation_piece_6)
      rotation_piece_B

/-- The initial cursor `C0`, evaluated. -/
theorem C0_eq : C0 = initialCursorC :=
  rotN_trans (m := 1400) (n := 201) (rotN_trans (m := 1200) (n := 200) (rotN_trans (m := 1000) (n :=
      200) (rotN_trans (m := 800) (n := 200) (rotN_trans (m := 600) (n := 200) (rotN_trans (m :=
      400) (n := 200) (rotN_trans (m := 200) (n := 200) rotation_piece_0 rotation_piece_1)
      rotation_piece_2) rotation_piece_3) rotation_piece_4) rotation_piece_5) rotation_piece_6)
      rotation_piece_C

theorem demo_chunk_0 :
    runD hd 40 X0 A0 B0 C0 = some (X1, DA1, DB1, DC1) :=
  by
  rw [B0_eq, C0_eq]
  exact runD_trans (m := 20) (n := 20) demo_piece_0_0 demo_piece_0_1

theorem demo_chunk_1 :
    runD hd 40 X1 DA1 DB1 DC1 = some (X2, DA2, DB2, DC2) :=
  runD_trans (m := 20) (n := 20) demo_piece_1_0 demo_piece_1_1

theorem demo_chunk_2 :
    runD hd 40 X2 DA2 DB2 DC2 = some (X3, DA3, DB3, DC3) :=
  runD_trans (m := 20) (n := 20) demo_piece_2_0 demo_piece_2_1

theorem demo_chunk_3 :
    runD hd 40 X3 DA3 DB3 DC3 = some (X4, DA4, DB4, DC4) :=
  runD_trans (m := 20) (n := 20) demo_piece_3_0 demo_piece_3_1

theorem demo_chunk_4 :
    runD hd 40 X4 DA4 DB4 DC4 = some (X5, DA5, DB5, DC5) :=
  runD_trans (m := 20) (n := 20) demo_piece_4_0 demo_piece_4_1

theorem demo_chunk_5 :
    runD hd 40 X5 DA5 DB5 DC5 = some (X6, DA6, DB6, DC6) :=
  runD_trans (m := 20) (n := 20) demo_piece_5_0 demo_piece_5_1

theorem demo_chunk_6 :
    runD hd 40 X6 DA6 DB6 DC6 = some (X7, DA7, DB7, DC7) :=
  runD_trans (m := 20) (n := 20) demo_piece_6_0 demo_piece_6_1

theorem demo_chunk_7 :
    runD hd 40 X7 DA7 DB7 DC7 = some (X8, DA8, DB8, DC8) :=
  runD_trans (m := 20) (n := 20) demo_piece_7_0 demo_piece_7_1

theorem demo_chunk_8 :
    runD hd 40 X8 DA8 DB8 DC8 = some (X9, DA9, DB9, DC9) :=
  runD_trans (m := 20) (n := 20) demo_piece_8_0 demo_piece_8_1

theorem demo_chunk_9 :
    runD hd 40 X9 DA9 DB9 DC9 = some (X10, DA10, DB10, DC10) :=
  runD_trans (m := 20) (n := 20) demo_piece_9_0 demo_piece_9_1

end Fig8C
