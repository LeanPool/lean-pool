/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

/-!
# Fixed-point trigonometric arithmetic

Integer Taylor evaluation and quadrant reduction on a fixed scale of `2^36`.
The real error estimates live in `TrigBounds`.
-/

@[expose] public section

namespace Erdos36.TrigBounds

/-- Fixed-point scale 2^36 for trigonometric arithmetic. -/
def TS : Int := 68719476736       -- 2^36
/-- Rounded-down value of π on the fixed-point scale. -/
def piLo36 : Int := 215888603272  -- floor(π * 2^36)
/-- Rounded-up value of π on the fixed-point scale. -/
def piHi36 : Int := 215888603273  -- ceil(π * 2^36)
/-- Rounded-down value of π/2 on the fixed-point scale. -/
def piHalfLo36 : Int := 107944301636
/-- Rounded-up value of π/2 on the fixed-point scale. -/
def piHalfHi36 : Int := 107944301637
/-- Rounded-down cutoff 0.8 for the small-angle Taylor evaluator. -/
def yMax36 : Int := 54975581388   -- floor(0.8 * 2^36)

/-- Fixed-point power $p_k \approx \lfloor (y / 2^{36})^k \cdot 2^{36} \rfloor$. -/
def pow36 (y : Int) : Nat → Int
  | 0 => TS
  | k + 1 => (pow36 y k * y) / TS

/-- Evaluate `sin (y / 2^36)` and `cos (y / 2^36)` for `0 ≤ y ≤ yMax36` (error `≤ 20 / 2^36`). -/
def sinCosSmall (y : Int) : Int × Int :=
  let p1 := y
  let p2 := (p1 * y) / TS
  let p3 := (p2 * y) / TS
  let p4 := (p3 * y) / TS
  let p5 := (p4 * y) / TS
  let p6 := (p5 * y) / TS
  let p7 := (p6 * y) / TS
  let p8 := (p7 * y) / TS
  let p9 := (p8 * y) / TS
  let p10 := (p9 * y) / TS
  let p11 := (p10 * y) / TS
  let s := p1 - p3 / 6 + p5 / 120 - p7 / 5040 + p9 / 362880 - p11 / 39916800
  let c := TS - p2 / 2 + p4 / 24 - p6 / 720 + p8 / 40320 - p10 / 3628800
  (s, c)

/-- Quadrant-reduced fixed-point `(sMid, cMid, err)` for arbitrary angle interval `[xLo/2^36,
xHi/2^36]`. -/
def sinCosInt (xLo xHi : Int) : Int × Int × Int :=
  let xMid := (xLo + xHi) / 2
  let xRad := (xHi - xLo + 1) / 2
  let q := (2 * xMid + piHalfLo36) / (2 * piHalfLo36)
  let rMid := xMid - q * piHalfLo36
  let y : Int := Int.natAbs rMid
  if y ≤ yMax36 then
    let (s0, c0) := sinCosSmall y
    let sr := if rMid < 0 then -s0 else s0
    let cr := c0
    let err := 20 + xRad + Int.natAbs q
    match q % 4 with
    | 0 => (sr, cr, err)
    | 1 => (cr, -sr, err)
    | 2 => (-sr, -cr, err)
    | _ => (-cr, sr, err)
  else
    (0, 0, TS)

end Erdos36.TrigBounds
