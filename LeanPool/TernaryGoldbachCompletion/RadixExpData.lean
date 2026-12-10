/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import Std

/-! # RadixExpData

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace RadixExp
/-- Integer endpoints for an enclosure whose denominator is supplied separately. -/
structure Interval where
  /-- The lower endpoint before division by the arithmetic scale. -/
  lo : Nat
  /-- The upper endpoint before division by the arithmetic scale. -/
  hi : Nat
  deriving Inhabited, DecidableEq

/-- The exact interval for one at the given scale. -/
def unit (scale : Nat) : Interval := ⟨scale, scale⟩

/-- The endpoints have one fixed denominator. Both products are rounded outwards. -/
def mul (scale : Nat) (a b : Interval) : Interval :=
  ⟨a.lo * b.lo / scale, a.hi * b.hi / scale + 1⟩

/-- A radix place's step interval and the table of its digit powers. -/
structure DigitRow where
  /-- The enclosure for one unit at this radix place. -/
  step : Interval
  /-- The enclosures for the powers of the step, indexed by digit. -/
  digits : Array Interval
  deriving Inhabited, DecidableEq

/-- Compute a digit power by successive outward-rounded multiplications. -/
def digit (scale : Nat) (step : Interval) : Nat → Interval
  | 0 => unit scale
  | n + 1 => mul scale (digit scale step n) step

/-- Generate the table of digit powers for a single radix place. -/
def oneRow (scale : Nat) (step : Interval) : DigitRow :=
  ⟨step, (Array.range 17).map (digit scale step)⟩

/-- Generate the exponential table by increasing the radix place at each row. -/
def table (scale : Nat) : Nat → Interval → List DigitRow
  | 0, _ => []
  | n + 1, step =>
    let row := oneRow scale step
    row :: table scale n row.digits[16]!

/-- Evaluate a scaled exponential enclosure by multiplying the intervals for its radix digits.
-/
def eval (scale : Nat) : List DigitRow → Nat → Interval
  | [], _ => unit scale
  | r::rs, n =>
    if n = 0 then unit scale else mul scale (r.digits[n%16]!) (eval scale rs (n / 16))

/-- A concrete table is built once. Arithmetic checks on it require no analysis imports. -/
def arithmeticScale := 2 ^ 248
/-- The number of exponential argument ticks per real unit. -/
def ticks := 2 ^ 112
/-- The fixed-point enclosure for the exponential of one tick. -/
def seed : Interval := ⟨arithmeticScale + arithmeticScale / ticks, arithmeticScale +
  arithmeticScale / ticks + 2 ^ 25⟩
/-- The generated 31-place radix table at the fixed arithmetic scale. -/
def standardRows := table arithmeticScale 31 seed

end RadixExp
