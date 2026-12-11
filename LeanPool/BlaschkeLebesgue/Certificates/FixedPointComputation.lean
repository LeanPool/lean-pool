/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Int.Notation

/-!
# Executable fixed-point arithmetic

This file contains the integer computations and data structures only. Their
real containment and derivative theorems are proved in the soundness modules.
Keeping this layer independent of analysis reduces certificate-check memory.
-/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.FixedPoint

/-- Fixed-point scaling denominator, a power of two determined by the precision. -/
def scale (precision : ℕ) : ℕ := 2 ^ precision

/-- Integer division rounding toward minus infinity, including for a negative denominator. -/
def floorDiv (a b : ℤ) : ℤ := if 0 ≤ b then a / b else (-a) / (-b)
/-- Integer division rounding toward plus infinity. -/
def ceilDiv (a b : ℤ) : ℤ := -floorDiv (-a) b

/-- Lower integer square-root endpoint for a nonnegative input. -/
def sqrtFloor (a : ℤ) : ℤ := a.toNat.sqrt
/-- Upper integer square-root endpoint for a nonnegative input. -/
def sqrtCeil (a : ℤ) : ℤ := let r := sqrtFloor a; if r * r = a then r else r + 1

/-- Run a given number of integer Newton steps from a candidate square root. -/
def newtonProposal : ℕ → ℕ → ℕ → ℕ
  | 0, _, guess => guess
  | fuel + 1, n, guess =>
    let next := (guess + n / guess) / 2
    if next < guess then newtonProposal fuel n next else guess

/-- Accept a Newton proposal when its square and the next square bracket the input. -/
def checkedNatSqrt (p n : ℕ) : ℕ :=
  let r := newtonProposal 12 n (2 ^ (p + 2))
  if r * r ≤ n ∧ n < (r + 1) * (r + 1) then r else Nat.sqrt n

/-- Lower integer square-root endpoint using the checked Newton shortcut. -/
def checkedSqrtFloor (p : ℕ) (a : ℤ) : ℤ := checkedNatSqrt p a.toNat
/-- Upper integer square-root endpoint using the checked lower endpoint. -/
def checkedSqrtCeil (p : ℕ) (a : ℤ) : ℤ :=
  let r := checkedSqrtFloor p a
  if r * r = a then r else r + 1

/-- A closed fixed-point interval represented by two signed integer endpoints. -/
structure Interval where
  /-- The lower endpoint in fixed-point units. -/
  lo : ℤ
  /-- The upper endpoint in fixed-point units. -/
  hi : ℤ
  deriving DecidableEq, Inhabited

namespace Interval

/-- Embed an integer as an exact singleton at precision `p`. -/
def integer (p : ℕ) (a : ℤ) : Interval := ⟨a * scale p, a * scale p⟩
/-- Enclose a rational value by rounding its quotient outward. -/
def rational (p : ℕ) (a b : ℤ) : Interval :=
  ⟨floorDiv (a * scale p) b, ceilDiv (a * scale p) b⟩
/-- Take the lower endpoint of the first interval and the upper endpoint of the second. -/
def span (I J : Interval) : Interval := ⟨I.lo, J.hi⟩
/-- Negate the interval, reversing the endpoints. -/
def neg (I : Interval) : Interval := ⟨-I.hi, -I.lo⟩
/-- Add interval endpoints to enclose a sum. -/
def add (I J : Interval) : Interval := ⟨I.lo + J.lo, I.hi + J.hi⟩
/-- Enclose a difference by adding the negated second interval. -/
def sub (I J : Interval) : Interval := add I (neg J)
/-- Enclose all four endpoint products and round outward. -/
def mulSpec (p : ℕ) (I J : Interval) : Interval :=
  ⟨floorDiv (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) (scale p),
    ceilDiv (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) (scale p)⟩

/-- Convert endpoints from twice the precision with directed dyadic rounding. -/
def scaled (p : ℕ) (l h : ℤ) : Interval := ⟨l >>> p, -((-h) >>> p)⟩

/-- Choose the extremal corners from the signs of the two intervals. -/
def mul (p : ℕ) (I J : Interval) : Interval :=
  if I.lo == 0 && I.hi == 0 then ⟨0, 0⟩
  else if J.lo == 0 && J.hi == 0 then ⟨0, 0⟩
  else if I.hi < I.lo || J.hi < J.lo then mulSpec p I J
  else if 0 ≤ I.lo then
    if 0 ≤ J.lo then scaled p (I.lo * J.lo) (I.hi * J.hi)
    else if J.hi ≤ 0 then scaled p (I.hi * J.lo) (I.lo * J.hi)
    else scaled p (I.hi * J.lo) (I.hi * J.hi)
  else if I.hi ≤ 0 then
    if 0 ≤ J.lo then scaled p (I.lo * J.hi) (I.hi * J.lo)
    else if J.hi ≤ 0 then scaled p (I.hi * J.hi) (I.lo * J.lo)
    else scaled p (I.lo * J.hi) (I.lo * J.lo)
  else if 0 ≤ J.lo then scaled p (I.lo * J.hi) (I.hi * J.hi)
  else if J.hi ≤ 0 then scaled p (I.hi * J.lo) (I.lo * J.lo)
  else scaled p (min (I.lo * J.hi) (I.hi * J.lo)) (max (I.lo * J.lo) (I.hi * J.hi))
/-- Round the reciprocals of the reversed endpoints outward, valid away from zero. -/
def inv (p : ℕ) (I : Interval) : Interval :=
  ⟨floorDiv ((scale p : ℤ) ^ 2) I.hi, ceilDiv ((scale p : ℤ) ^ 2) I.lo⟩
/-- Enclose a quotient by multiplying with the reciprocal interval. -/
def div (p : ℕ) (I J : Interval) : Interval := mul p I (inv p J)
/-- Enclose square roots of a nonnegative interval by outward integer rounding. -/
def sqrt (p : ℕ) (I : Interval) : Interval :=
  ⟨checkedSqrtFloor p (I.lo * scale p), checkedSqrtCeil p (I.hi * scale p)⟩
/-- Sign-case specification of the interval square. -/
def sqSpec (p : ℕ) (I : Interval) : Interval :=
  if 0 ≤ I.lo then mul p I I
  else if I.hi ≤ 0 then mul p (neg I) (neg I)
  else ⟨0, ceilDiv (max (I.lo * I.lo) (I.hi * I.hi)) (scale p)⟩
/-- Compute the interval square using monotonicity on each side of zero. -/
def sq (p : ℕ) (I : Interval) : Interval :=
  if I.hi < I.lo then sqSpec p I
  else if 0 ≤ I.lo then scaled p (I.lo * I.lo) (I.hi * I.hi)
  else if I.hi ≤ 0 then scaled p (I.hi * I.hi) (I.lo * I.lo)
  else scaled p 0 (max (I.lo * I.lo) (I.hi * I.hi))
/-- Apply the positive-part function monotonically to the two endpoints. -/
def pos (I : Interval) : Interval := ⟨max 0 I.lo, max 0 I.hi⟩
/-- Expand an interval just enough to contain zero. -/
def hullzero (I : Interval) : Interval := ⟨min 0 I.lo, max 0 I.hi⟩
/-- Maximum possible absolute value in an ordered interval, in fixed-point units. -/
def absMax (I : Interval) : ℤ := max (-I.lo) I.hi
/-- Certify that zero is outside an interval. -/
def invCheck (I : Interval) : Bool := decide (0 < I.lo ∨ I.hi < 0)
/-- Certify that the entire interval is nonnegative. -/
def sqrtCheck (I : Interval) : Bool := decide (0 ≤ I.lo)
/-- Certify strict positivity throughout the interval. -/
def positiveCheck (I : Interval) : Bool := decide (0 < I.lo)

end Interval

/-- Fixed-point enclosures of a quantity and its first two derivatives. -/
structure Jet where
  /-- An interval enclosing the value. -/
  v : Interval
  /-- An interval enclosing the first derivative. -/
  d : Interval
  /-- An interval enclosing the second derivative. -/
  dd : Interval
  deriving DecidableEq, Inhabited

namespace Jet

/-- An interval jet for a constant input, with exact zero derivatives. -/
def const (p : ℕ) (v : Interval) : Jet := ⟨v, Interval.integer p 0, Interval.integer p 0⟩
/-- An interval jet for an independent input, with exact derivatives one and zero. -/
def var (p : ℕ) (v : Interval) : Jet := ⟨v, Interval.integer p 1, Interval.integer p 0⟩
/-- Negate the value and both derivatives of an interval jet. -/
def neg (a : Jet) : Jet := ⟨a.v.neg, a.d.neg, a.dd.neg⟩
/-- Add interval jets componentwise. -/
def add (a b : Jet) : Jet := ⟨a.v.add b.v, a.d.add b.d, a.dd.add b.dd⟩
/-- Enclose the difference and derivatives by adding the negated second jet. -/
def sub (a b : Jet) : Jet := add a b.neg
/-- Enclose a product and its derivatives by the product rules. -/
def mul (p : ℕ) (a b : Jet) : Jet :=
  ⟨Interval.mul p a.v b.v,
    (Interval.mul p a.d b.v).add (Interval.mul p a.v b.d),
    ((Interval.mul p a.dd b.v).add (Interval.mul p (Interval.mul p (Interval.integer p 2) a.d)
      b.d)).add
      (Interval.mul p a.v b.dd)⟩
/-- Enclose a square and its derivatives using the repeated-factor rules. -/
def sq (p : ℕ) (a : Jet) : Jet :=
  ⟨Interval.sq p a.v, Interval.mul p (Interval.mul p (Interval.integer p 2) a.v) a.d,
    Interval.mul p (Interval.integer p 2) ((Interval.sq p a.d).add (Interval.mul p a.v a.dd))⟩
/-- Combine interval jet data by the first- and second-order chain rules. -/
def comp (p : ℕ) (a : Jet) (v d dd : Interval) : Jet :=
  ⟨v, Interval.mul p d a.d, (Interval.mul p dd (Interval.sq p a.d)).add (Interval.mul p d a.dd)⟩
/-- Enclose the reciprocal jet when the input value interval avoids zero. -/
def inv (p : ℕ) (a : Jet) : Jet :=
  let v := Interval.inv p a.v
  comp p a v (Interval.sq p v).neg (Interval.mul p (Interval.mul p (Interval.integer p 2) v)
      (Interval.sq p v))
/-- Enclose a quotient jet by multiplication with the reciprocal jet. -/
def div (p : ℕ) (a b : Jet) : Jet := mul p a (inv p b)
/-- Enclosure of the denominator `2 * sqrt x` of the first square-root derivative. -/
def sqrtDenom1 (p : ℕ) (a : Jet) : Interval := Interval.mul p (Interval.integer p 2) (Interval.sqrt
    p a.v)
/-- Enclosure of the denominator `4 * x * sqrt x` of the second square-root derivative. -/
def sqrtDenom2 (p : ℕ) (a : Jet) : Interval :=
  let v := Interval.sqrt p a.v
  Interval.mul p (Interval.mul p (Interval.integer p 4) (Interval.sq p v)) v
/-- Enclose the square-root jet by composing with interval bounds on its derivatives. -/
def sqrt (p : ℕ) (a : Jet) : Jet :=
  comp p a (Interval.sqrt p a.v) (Interval.div p (Interval.integer p 1) (sqrtDenom1 p a))
    (Interval.div p (Interval.integer p (-1)) (sqrtDenom2 p a))
/-- Check strict positivity and certify that neither derivative denominator contains zero. -/
def sqrtCheck (p : ℕ) (a : Jet) : Bool :=
  a.v.positiveCheck && (sqrtDenom1 p a).invCheck && (sqrtDenom2 p a).invCheck

end Jet

end BlaschkeLebesgue.Certificates.FixedPoint
