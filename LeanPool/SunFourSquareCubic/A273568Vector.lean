/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import Std

/-! # Vector -/

@[expose] public section

namespace Sun273568.Batch

/-- Parallel bit planes for many nonnegative integers. -/
abbrev Planes := List Nat

/-- The read data for the vector construction. -/
def read (i : Nat) : Planes → Nat
  | [] => 0
  | a::as => (a.testBit i).toNat + 2 * read i as

/-- The numerical ones parameter for the vector construction. -/
def ones (n : Nat) : Nat := (1 <<< n) - 1

/-- The carry data for the vector construction. -/
def carry : Planes → Nat → Planes
  | [], c => [c]
  | a::as, c => (a ^^^ c) :: carry as (a &&& c)

/-- The plus data for the vector construction. -/
def plus : Planes → Planes → Nat → Planes
  | [], bs, c => carry bs c
  | a::as, [], c => (a ^^^ c) :: plus as [] (a &&& c)
  | a::as, b::bs, c =>
    let s := a ^^^ b
    (s ^^^ c) :: plus as bs ((a &&& b) ||| (s &&& c))

/-- The add data for the vector construction. -/
def add (x y : Planes) := plus x y 0

/-- The gate data for the vector construction. -/
def gate (a : Nat) (x : Planes) := x.map (fun b => a &&& b)

/-- The mul data for the vector construction. -/
def mul (y : Planes) : Planes → Planes
  | [] => []
  | a::as => add (gate a y) (0 :: mul y as)

/-- The any bit data for the vector construction. -/
def anyBit : Planes → Nat
  | [] => 0
  | a::as => a ||| anyBit as

/-- The diff data for the vector construction. -/
def diff : Planes → Planes → Nat
  | [], bs => anyBit bs
  | a::as, [] => a ||| diff as []
  | a::as, b::bs => (a ^^^ b) ||| diff as bs

/-- Check the same condition in the vector reduction. -/
def same (n : Nat) (x y : Planes) : Bool := (diff x y &&& ones n) == 0

/-- The num data for the vector construction. -/
def num (n k : Nat) : Nat → Planes
  | 0 => []
  | j + 1 => (if k % 2 = 0 then 0 else ones n) :: num n (k / 2) j

/-- Parallel bit planes encoding a finite rectangle of arithmetic witnesses. -/
structure Block where
  /-- The number of encoded columns. -/
  w : Nat
  /-- The number of encoded rows. -/
  h : Nat
  /-- The bit planes of the initial positions. -/
  first : Planes
  /-- The m component of the block data. -/
  m : Planes
  /-- The destination vector after applying the rotation. -/
  y : Planes
  /-- The z component of the block data. -/
  z : Planes
  /-- The s component of the block data. -/
  s : Planes
  /-- The distinguished input direction for the local check. -/
  d : Planes

/-- The norm data for the vector construction. -/
def norm (b : Block) :=
  add (0 :: add (mul b.s b.s) (mul b.d b.d)) (add (mul b.y b.y) (mul b.z b.z))

/-- Check the test condition in the vector reduction. -/
def test (b : Block) : Bool :=
  let r := norm b
  let n := b.w * (b.h - 1)
  same (b.w * b.h) (add b.s b.y) (add (mul (mul b.m b.m) b.m) (0::b.z)) &&
    same b.w r b.first &&
    same n (r.map (fun x => x >>> b.w)) (add r (num n 6463230 23))

end Sun273568.Batch
