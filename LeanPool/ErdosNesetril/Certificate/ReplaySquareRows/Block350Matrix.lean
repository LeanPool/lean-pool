/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block350Input
public import LeanPool.ErdosNesetril.Certificate.ReplayMatrixTiles
public import LeanPool.ErdosNesetril.Replay.Matrix.Block350.B000
public import LeanPool.ErdosNesetril.Replay.Matrix.Block350.B003
public import LeanPool.ErdosNesetril.Replay.Matrix.Block350.B006
public import LeanPool.ErdosNesetril.Replay.Matrix.Block350.B009
public import LeanPool.ErdosNesetril.Replay.Matrix.Block350.B012
public import LeanPool.ErdosNesetril.Replay.Matrix.Block350.B015

/-! Check the exact matrix and square-decomposition data for the flag certificate for block
350. -/

@[expose] public section

section
namespace EN.Certificate.ReplaySquareRows.Block350


/-- The matrix row groups, in row order. -/
noncomputable def matrixParts : List (List (List Int)) := [matrixPart0, matrixPart8,
    matrixPart16, matrixPart24, matrixPart32, matrixPart40, matrixPart48, matrixPart56,
    matrixPart64, matrixPart72, matrixPart80, matrixPart88, matrixPart96, matrixPart104,
    matrixPart112, matrixPart120, matrixPart128, matrixPart136, matrixPart144, matrixPart152,
    matrixPart160, matrixPart168, matrixPart176, matrixPart184, matrixPart192, matrixPart200,
    matrixPart208, matrixPart216, matrixPart224, matrixPart232, matrixPart240, matrixPart248,
    matrixPart256, matrixPart264, matrixPart272, matrixPart280, matrixPart288, matrixPart296,
    matrixPart304, matrixPart312, matrixPart320, matrixPart328, matrixPart336, matrixPart344,
    matrixPart352, matrixPart360, matrixPart368, matrixPart376, matrixPart384, matrixPart392,
    matrixPart400, matrixPart408, matrixPart416, matrixPart424, matrixPart432, matrixPart440,
    matrixPart448]

/-- The complete matrix of integer numerators in row order. -/
noncomputable def matrixRows : List (List Int) := matrixParts.flatten

/-- The number of complete matrix rows covered by this tile. -/
noncomputable def tileWidth (tile : Fin 57) : ℕ := min 8 (450 - 8 * tile.val)

/-- The integer numerator rows stored together in one matrix tile. -/
noncomputable def tileRows (tile : Fin 57) : List (List Int) := #[matrixPart0, matrixPart8,
    matrixPart16, matrixPart24, matrixPart32, matrixPart40, matrixPart48, matrixPart56,
    matrixPart64, matrixPart72, matrixPart80, matrixPart88, matrixPart96, matrixPart104,
    matrixPart112, matrixPart120, matrixPart128, matrixPart136, matrixPart144, matrixPart152,
    matrixPart160, matrixPart168, matrixPart176, matrixPart184, matrixPart192, matrixPart200,
    matrixPart208, matrixPart216, matrixPart224, matrixPart232, matrixPart240, matrixPart248,
    matrixPart256, matrixPart264, matrixPart272, matrixPart280, matrixPart288, matrixPart296,
    matrixPart304, matrixPart312, matrixPart320, matrixPart328, matrixPart336, matrixPart344,
    matrixPart352, matrixPart360, matrixPart368, matrixPart376, matrixPart384, matrixPart392,
    matrixPart400, matrixPart408, matrixPart416, matrixPart424, matrixPart432, matrixPart440,
    matrixPart448][tile.val]!

theorem tileRows_eq (tile : Fin 57) : tileRows tile =
    squareRowsFrom block 450 4503599627370496 (8 * tile.val) (tileWidth tile) := by
  fin_cases tile
  · exact matrixPartChecked0
  · exact matrixPartChecked8
  · exact matrixPartChecked16
  · exact matrixPartChecked24
  · exact matrixPartChecked32
  · exact matrixPartChecked40
  · exact matrixPartChecked48
  · exact matrixPartChecked56
  · exact matrixPartChecked64
  · exact matrixPartChecked72
  · exact matrixPartChecked80
  · exact matrixPartChecked88
  · exact matrixPartChecked96
  · exact matrixPartChecked104
  · exact matrixPartChecked112
  · exact matrixPartChecked120
  · exact matrixPartChecked128
  · exact matrixPartChecked136
  · exact matrixPartChecked144
  · exact matrixPartChecked152
  · exact matrixPartChecked160
  · exact matrixPartChecked168
  · exact matrixPartChecked176
  · exact matrixPartChecked184
  · exact matrixPartChecked192
  · exact matrixPartChecked200
  · exact matrixPartChecked208
  · exact matrixPartChecked216
  · exact matrixPartChecked224
  · exact matrixPartChecked232
  · exact matrixPartChecked240
  · exact matrixPartChecked248
  · exact matrixPartChecked256
  · exact matrixPartChecked264
  · exact matrixPartChecked272
  · exact matrixPartChecked280
  · exact matrixPartChecked288
  · exact matrixPartChecked296
  · exact matrixPartChecked304
  · exact matrixPartChecked312
  · exact matrixPartChecked320
  · exact matrixPartChecked328
  · exact matrixPartChecked336
  · exact matrixPartChecked344
  · exact matrixPartChecked352
  · exact matrixPartChecked360
  · exact matrixPartChecked368
  · exact matrixPartChecked376
  · exact matrixPartChecked384
  · exact matrixPartChecked392
  · exact matrixPartChecked400
  · exact matrixPartChecked408
  · exact matrixPartChecked416
  · exact matrixPartChecked424
  · exact matrixPartChecked432
  · exact matrixPartChecked440
  · exact matrixPartChecked448

/-- The matrix tile containing the selected row. -/
noncomputable def tileFor (i : Fin 450) : Fin 57 := ⟨i.val / 8, by have := i.isLt; omega⟩

/-- The integer numerator row recovered from its position in the tiled matrix. -/
noncomputable def matrixRow (i : Fin 450) : List Int := ((tileRows (tileFor i))[i.val % 8]?).getD []

theorem matrixRow_eq (i : Fin 450) : matrixRow i = List.ofFn (fun j : Fin 450 =>
    replaySquareNumerator block 4503599627370496 i.val j.val) := by
  have hlt : i.val % 8 < tileWidth (tileFor i) := by
    have hi := i.isLt
    simp only [tileWidth, tileFor, lt_min_iff]
    omega
  have hi : 8 * (tileFor i).val + i.val % 8 = i.val := by
    change 8 * (i.val / 8) + i.val % 8 = i.val
    omega
  rw [matrixRow, tileRows_eq, squareRowsFrom, List.getElem?_ofFn, dite_eq_left hlt,
    Option.getD_some]
  simp only [hi]

/-- The rational matrix reconstructed from the integer numerator rows and scale. -/
noncomputable def matrixQ (i j : Fin 450) : ℚ := (((matrixRow i)[j.val]?.getD 0 : Int) : ℚ) /
    4503599627370496

theorem matrixQ_eq (i j : Fin 450) : matrixQ i j = replaySquareCoefficient block i.val j.val :=
  replaySquareCoefficient_of_row block 450 4503599627370496 i.val _ (matrixRow_eq i) denOK (by
    decide) j


end EN.Certificate.ReplaySquareRows.Block350
end
