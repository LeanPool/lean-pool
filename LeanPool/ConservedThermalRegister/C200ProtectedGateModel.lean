/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

/-! # Compact bit-work syntax and the explicitly paid arithmetic tape step -/

@[expose] public section
namespace C200.Protected.Gates

/-- The three physical Boolean gate operations used by the word adder. -/
inductive Gate | xor | and | or

/-- Apply one primitive Boolean gate to two bits, charging one operation. -/
def runGate (op : Gate) (x y : Bool) : Bool × Nat :=
  match op with
  | .xor => (xor x y, 1)
  | .and => (x && y, 1)
  | .or => (x || y, 1)

/-- Six actually fired Boolean gates (including the repeated xor); outputs
    are only the sum bit and the outgoing carry. -/
def addColumn (x y c : Bool) : Bool × Bool × Nat :=
  let u := runGate .xor x y
  let s := runGate .xor u.1 c
  let t := runGate .and x y
  let v := runGate .xor x y
  let w := runGate .and v.1 c
  let r := runGate .or t.1 w.1
  (s.1, r.1, u.2 + s.2 + t.2 + v.2 + w.2 + r.2)

/-- Walk two little-endian tapes; an exhausted side supplies false. Only
    local tape heads may be inspected or written and each column is charged. -/
def ripple : List Bool → List Bool → Bool → List Bool × Nat
  | [], [], c => ([c], 0)
  | [], y :: ys, c =>
    let col := addColumn false y c
    let rest := ripple [] ys col.2.1
    (col.1 :: rest.1, rest.2 + col.2.2)
  | x :: xs, [], c =>
    let col := addColumn x false c
    let rest := ripple xs [] col.2.1
    (col.1 :: rest.1, rest.2 + col.2.2)
  | x :: xs, y :: ys, c =>
    let col := addColumn x y c
    let rest := ripple xs ys col.2.1
    (col.1 :: rest.1, rest.2 + col.2.2)

/-- A shift-and-add tape computation, charging each bit branch and every
    recursive ripple gate. There is no unit-cost arbitrary-width multiply. -/
def multiply : List Bool → List Bool → List Bool × Nat
  | [], _ => ([], 0)
  | x :: xs, ys =>
    let rest := multiply xs ys
    if x then
      let out := ripple ys (false :: rest.1) false
      (out.1, rest.2 + out.2 + 1)
    else (false :: rest.1, rest.2 + 1)

end C200.Protected.Gates
end
