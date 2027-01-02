/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Cycles
public import LeanPool.SunFourSquareCubic.A273568Sieve

/-! # Geo Defs -/

@[expose] public section

namespace Sun273568.Geo

/-- The cut data for the geo defs construction. -/
def cut (p : Int) (v : Vec) : Vec := (v.1 % p,v.2.1 % p,v.2.2 % p)

/-- The unpack data for the geo defs construction. -/
def unpack (p i : Nat) : Vec := (↑(i % p),↑(i / p % p),↑(i / p / p % p))

/-- Check the orth condition in the geo defs reduction. -/
def orth (M : Mat) (h : Int) : Bool :=
  right (act M (1,0,0)) M == (h ^ 2,0,0) &&
  right (act M (0,1,0)) M == (0,h ^ 2,0) &&
  right (act M (0,0,1)) M == (0,0,h ^ 2)

/-- The norm9 data for the geo defs construction. -/
def norm9 (i : Nat) := let v := unpack 9 i; dot v v % 3 == 2
/-- The norm5 data for the geo defs construction. -/
def norm5 (i : Nat) := let v := unpack 5 i; let r := dot v v % 5; r == 0 || r == 1 || r == 4
/-- The wanted data for the geo defs construction. -/
def wanted :=
  repeatBits 729 (bits norm9 729) 7 &&& repeatBits 125 (bits norm5 125) 10 &&& ((1 <<< 91125) -
    1)

/-- The plane data for the geo defs construction. -/
def plane (p : Nat) (d : Vec) (i : Nat) := dot d (unpack p i) % (p : Int) == 0

/-- The move data used by the geo defs argument. -/
structure Move where
  /-- The m component of the move data. -/
  M : Mat
  /-- The distinguished input direction for the local check. -/
  d : Vec
  /-- The s component of the move data. -/
  s : Vec
  /-- The e component of the move data. -/
  e : Vec
  /-- The t component of the move data. -/
  t : Vec

/-- Combine the clipped masks through the specified row index. -/
def rows (p : Int) (M : Mat) (d s : Vec) : Bool :=
  cut p M.1 == cut p (scale s.1 d) &&
  cut p M.2.1 == cut p (scale s.2.1 d) &&
  cut p M.2.2 == cut p (scale s.2.2 d)

/-- The cover data for the geo defs construction. -/
def cover (a : Move) :=
  repeatBits 729 (bits (plane 9 a.d) 729) 7 &&& repeatBits 125 (bits (plane 5 a.e) 125) 10

/-- The lo data for the geo defs construction. -/
def lo (f b r : Vec) : Int :=
  dot f b - ((f.1.natAbs : Int) * r.1 + (f.2.1.natAbs : Int) * r.2.1 + (f.2.2.natAbs : Int) *
    r.2.2)
/-- The hi data for the geo defs construction. -/
def hi (b r : Vec) : Int :=
  ((b.1.natAbs : Int) + r.1) ^ 2 + ((b.2.1.natAbs : Int) + r.2.1) ^ 2 + ((b.2.2.natAbs : Int) +
    r.2.2) ^ 2

/-- Check the valid condition in the geo defs reduction. -/
def valid (x b r : Vec) (a : Move) : Bool :=
  let f := right (-1,-2,4) a.M
  let g := right (1,-4,-2) a.M
  let j := right (4,1,1) a.M
  let u := right (2,-1,1) a.M
  orth a.M 45 && rows 9 a.M a.d a.s && rows 5 a.M a.e a.t &&
  ((dot f x + 45) % 11 == 0) && ((dot g x + 45) % 11 == 0) &&
  (decide (0 ≤ lo f b r) || decide (0 ≤ lo g b r)) &&
  decide (0 ≤ lo j b r) && decide (0 ≤ lo u b r) &&
  decide (16 * 45 ^ 2 * hi b r ≤ (8 * lo u b r) ^ 2)

/-- The union data for the geo defs construction. -/
def union : List Move → Nat
  | [] => 0
  | a::as => cover a ||| union as

/-- A finite subdivision tree carrying the covering data at its nodes. -/
inductive Tree where
  | leaf (moves : List Move)
  | branch (a b c d : Tree)

/-- The child data for the geo defs construction. -/
def child (b r : Vec) (i j k : Int) : Vec :=
  (2 * b.1 + i * r.1,2 * b.2.1 + j * r.2.1,2 * b.2.2 + k * r.2.2)

/-- The ok data for the geo defs construction. -/
def ok (x : Vec) (b r : Vec) : Tree → Bool
  | .leaf l => l.all (valid x b r) && ((union l &&& wanted) == wanted)
  | .branch a c d e =>
    ok x (child b r 1 1 1) r a && ok x (child b r 1 (-1) (-1)) r c &&
    ok x (child b r (-1) 1 (-1)) r d && ok x (child b r (-1) (-1) 1) r e

end Sun273568.Geo
