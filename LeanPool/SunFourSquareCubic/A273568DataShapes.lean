/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import Std

/-! # Bitsets for sums of squares -/

@[expose] public section

namespace Sun273568.D

/-- Set the requested number of least significant bits. -/
def low (n : Nat) : Nat := (1 <<< n) - 1
/-- Mark the square values in the specified residue class. -/
def radial (a : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => radial a i ||| (1 <<< ((3 * i + a) ^ 2 / 3))

/-- Select the square-value mask for a residue class. -/
def getR (R a : Nat) : Nat :=
  if a = 0 then radial 0 R else if a = 1 then radial 1 R else radial 2 R

/-- The base displacement of a clipped square-sum strip. -/
def term (t z : Nat) : Nat := (2 * t ^ 2 + 3 * z ^ 2 + 2) / 3

/-- A finite mask of candidate square sums in a single row. -/
def strip (B R t z : Nat) : Nat :=
  let u := term t z
  let neg := getR R ((2 * t) % 3) &&& low ((2 * t) ^ 2 / 3 + 1)
  let pos := getR R (t % 3) &&& low (t ^ 2 / 3 + 1)
  ((neg ||| pos) &&& low (B - u)) <<< u

/-- Combine the clipped masks through the specified row index. -/
def rows (B R m : Nat) : Nat → Nat
  | 0 => 0
  | z + 1 => rows B R m z ||| strip B R (m + 2 * z) z

/-- Combine the row masks over the prescribed range of cubic parameters. -/
def make (B R Z K : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => make B R Z K m ||| rows B R (K * m ^ 3) Z

/-- A divide-and-conquer union of translated copies of a bitset. -/
def tree (b : Nat) : Nat → Nat → Nat
  | 0, _ => b
  | k + 1, i =>
    let j := i + 2 ^ k
    tree b k i ||| (tree b k j <<< (2 * j ^ 2 - 2 * i ^ 2))

/-- Extend a periodically repeated bitset. -/
def tile (p b : Nat) : Nat → Nat
  | 0 => b
  | k + 1 =>
    let v := tile p b k
    v ||| (v <<< (p * 2 ^ k))

/-- The base1 data for the data shapes construction. -/
def base1 := make 393216 364 328 1 8

/-- The shift1 data for the data shapes construction. -/
def shift1 := tree base1 12 0 ||| (tree base1 8 4096 <<< 33554432)

/-- The need1 data for the data shapes construction. -/
def need1 := tile 16 65534 22 &&& low 36000001

/-- The numerical extra1 parameter for the data shapes construction. -/
def extra1 : Nat := (1 <<< 14) ||| (1 <<< 155)



/-- Combine certified strips over a consecutive interval of row indices. -/
def rowBlock (B R m start : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 =>
    rowBlock B R m start count ||| strip B R (m + 2 * (start + count)) (start + count)

theorem rows_append_block (B R m start count : Nat) :
    rows B R m (start + count) = rows B R m start ||| rowBlock B R m start count := by
  induction count with
  | zero => simp [rowBlock]
  | succ count ih => rw [Nat.add_succ, rows, rowBlock, ih, Nat.or_assoc]

end Sun273568.D
