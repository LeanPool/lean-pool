/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import Std

/-! # ScaledData

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace ScaledGrid

/-- All recorded rational endpoints for this strip are exactly representable at this scale. -/
def scale : Int := 9134385233318143238773030204476768872849578393600000000000000000000
/-- A lower endpoint for pi in units of the fixed-point scale. -/
def piLo : Int := (314159265358979323846 : Int) * (scale / 10 ^ 20)
/-- An upper endpoint for pi in units of the fixed-point scale. -/
def piHi : Int := (314159265358979323847 : Int) * (scale / 10 ^ 20)

/-- A closed enclosure with integer endpoints in units of the global scale. -/
structure Bounds where
  /-- The lower fixed-point endpoint. -/
  lo : Int
  /-- The upper fixed-point endpoint. -/
  hi : Int
  deriving Inhabited, DecidableEq

/-- A fixed-point function argument and a claimed fixed-point enclosure. -/
structure Entry where
  /-- The fixed-point argument of a numerical lookup. -/
  x : Int
  /-- The fixed-point enclosure for the lookup value. -/
  b : Bounds
  deriving Inhabited

/-- Arithmetic operations and unary operations with lower and upper lookup references. -/
inductive Op where
  | lit | pi | add | neg | mul | inv | min | max | sqrt
  | atan (lo hi : Nat) | exp (lo hi : Nat) | log (lo hi : Nat)
  deriving Inhabited

/-- An operation with operand indices and a claimed fixed-point enclosure. -/
structure Node where
  /-- The operation represented by this arithmetic node. -/
  op : Op
  /-- The index of the node's left operand. -/
  left : Nat
  /-- The index of the node's right operand. -/
  right : Nat
  /-- The fixed-point enclosure claimed for the node. -/
  b : Bounds
  deriving Inhabited

/-- An indexed table with array leaves and relative branch cuts. -/
inductive Table (α : Type) where
  | leaf (a : Array α)
  | branch (cut : Nat) (l r : Table α)
  deriving Inhabited

/-- Read a table entry by following branch cuts, using the default outside a leaf array. -/
def Table.fetch [Inhabited α] : Table α → Nat → α
  | .leaf a, i => a.getD i default
  | .branch k l r, i => if i < k then l.fetch i else r.fetch (i - k)

/-- Check that the fixed-point interval `[l, h]` is contained in `b`. -/
def inside (b : Bounds) (l h : Int) : Bool := decide (b.lo ≤ l ∧ h ≤ b.hi)

/-- Check that a product of scaled endpoint integers lies in the result enclosure. -/
def oneProduct (b : Bounds) (a c : Int) : Bool :=
  decide (b.lo * scale ≤ a * c ∧ a * c ≤ b.hi * scale)

/-- Test lookup arguments and endpoint bounds for an increasing unary function. -/
def unaryTable (t : Nat → Entry) (l h : Nat) (s a : Bounds) :=
  decide ((t l).x = a.lo ∧ (t h).x = a.hi ∧ s.lo ≤ (t l).b.lo ∧ (t h).b.hi ≤ s.hi)

/-- Verify a fixed-point operation enclosure using its operands and lookup tables. -/
def Op.test (op : Op) (expT atanT : Nat → Entry) (s a b : Bounds) : Bool :=
  match op with
  | .lit => decide (s.lo = s.hi)
  | .pi => inside s piLo piHi
  | .add => inside s (a.lo + b.lo) (a.hi + b.hi)
  | .neg => inside s (-a.hi) (-a.lo)
  | .mul => oneProduct s a.lo b.lo && oneProduct s a.lo b.hi &&
      oneProduct s a.hi b.lo && oneProduct s a.hi b.hi
  | .inv => decide (0 < a.lo ∧ s.lo * a.hi ≤ scale * scale ∧ scale * scale ≤ s.hi * a.lo)
  | .min => inside s (Min.min a.lo b.lo) (Min.min a.hi b.hi)
  | .max => inside s (Max.max a.lo b.lo) (Max.max a.hi b.hi)
  | .sqrt => decide (0 ≤ s.hi ∧ s.lo * s.lo ≤ a.lo * scale ∧ a.hi * scale ≤ s.hi * s.hi)
  | .exp l h => unaryTable expT l h s a
  | .atan l h => unaryTable atanT l h s a
  | .log l h => decide ((expT l).x = s.lo ∧ (expT h).x = s.hi ∧
      (expT l).b.hi ≤ a.lo ∧ a.hi ≤ (expT h).b.lo)

/-- Read the bounds of a strictly earlier node, or use zero bounds. -/
def prior (pool : Nat → Node) (i j : Nat) : Bounds :=
  if j < i then (pool j).b else ⟨0, 0⟩

/-- Check a pool node against the bounds of its operands and the available lookup tables. -/
def testAt (pool : Nat → Node) (expT atanT : Nat → Entry) (i : Nat) :=
  let n := pool i
  n.op.test expT atanT n.b (prior pool i n.left) (prior pool i n.right)

/-- Run a Boolean certificate check on consecutive indices starting at `start`. -/
def segment (test : Nat → Bool) (start count : Nat) :=
  (Array.range count).all fun j => test (start + j)

/-- Every index in the half-open range passes the Boolean certificate check. -/
def Checked (test : Nat → Bool) (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → test i = true

theorem segment_sound {test : Nat → Bool} {lo size : Nat} (h : segment test lo size = true) :
    Checked test lo (lo + size) := by
  intro i hl hh
  have mem : i - lo < (Array.range size).size := by simp; omega
  have q := (Array.all_eq_true.mp h) (i - lo) mem
  simpa [Nat.add_sub_of_le hl] using q

theorem Checked.join {test : Nat → Bool} {a b c : Nat}
    (l : Checked test a b) (r : Checked test b c) : Checked test a c := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  · exact r i (Nat.le_of_not_lt h) hi

end ScaledGrid
