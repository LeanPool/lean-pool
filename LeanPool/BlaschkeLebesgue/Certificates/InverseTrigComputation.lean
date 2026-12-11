/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.FixedPointComputation

/-! # Executable inverse-trigonometric interval arithmetic

All operations use integers and directed rounding. `n` selects an even/odd
pair of arctangent partial sums. The soundness proofs are in a separate module.
-/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.FixedPoint.Interval

/-- Outward interval Horner evaluation of a truncation of the alternating arctangent series. -/
def atanHorner (p : ℕ) (w : Interval) (k : ℕ) : ℕ → Interval
  | 0 => integer p 0
  | n + 1 => add (rational p ((-1) ^ k) (2 * k + 1))
      (mul p w (atanHorner p w (k + 1) n))

/-- Enclose the arctangent of a nonnegative dyadic using alternating truncations. -/
def atanNonnegPoint (p n : ℕ) (a : ℤ) : Interval :=
  let A : Interval := ⟨a, a⟩
  let w := sq p A
  span (mul p A (atanHorner p w 0 (2 * n)))
    (mul p A (atanHorner p w 0 (2 * n + 1)))

/-- Enclose the arctangent of a dyadic using oddness to handle negative inputs. -/
def atanPoint (p n : ℕ) (a : ℤ) : Interval :=
  if a < 0 then neg (atanNonnegPoint p n (-a)) else atanNonnegPoint p n a

/-- Enclose arctangent on a domain interval by endpoint monotonicity. -/
def atan (p n : ℕ) (I : Interval) : Interval :=
  span (atanPoint p n I.lo) (atanPoint p n I.hi)

/-- Check that the argument interval is strictly within the series domain `(-1, 1)`. -/
def atanCheck (p : ℕ) (I : Interval) : Bool :=
  decide (-(scale p : ℤ) < I.lo ∧ I.hi < scale p)

/-- Return the arctangent enclosure only after checking the series domain. -/
def checkedAtan (p n : ℕ) (I : Interval) : Option Interval :=
  if atanCheck p I then some (atan p n I) else none

/-- An interval for π from the Machin identity and two checked arctangent evaluations. -/
def pi (p n : ℕ) : Option Interval :=
  (checkedAtan p n (rational p 1 5)).bind fun a ↦
    (checkedAtan p n (rational p 1 239)).map fun b ↦
      mul p (integer p 4) (sub (mul p (integer p 4) a) b)

/-- An arcsine enclosure from the arctangent reduction, with checked square root and quotient. -/
def asin (p n : ℕ) (I : Interval) : Option Interval :=
  let q := sub (integer p 1) (sq p I)
  if q.positiveCheck then
    let d := add (integer p 1) (sqrt p q)
    if d.invCheck then
      (checkedAtan p n (div p I d)).map (mul p (integer p 2))
    else none
  else none

/-- An arccosine enclosure from the identity π/2 minus arcsine. -/
def acos (p n : ℕ) (I : Interval) : Option Interval :=
  (pi p n).bind fun vpi ↦
    (asin p n I).map fun v ↦ sub (mul p (rational p 1 2) vpi) v

end BlaschkeLebesgue.Certificates.FixedPoint.Interval

namespace BlaschkeLebesgue.Certificates.FixedPoint.Jet

/-- Enclose the arctangent jet using interval bounds for its derivatives. -/
def atan (p n : ℕ) (a : Jet) : Option Jet :=
  (Interval.checkedAtan p n a.v).bind fun v ↦
    let w := Interval.add (Interval.integer p 1) (Interval.sq p a.v)
    if w.invCheck then
      let d := Interval.inv p w
      some (comp p a v d
        (Interval.mul p (Interval.mul p (Interval.integer p (-2)) a.v) (Interval.sq p d)))
    else none

/-- Enclose the arcsine jet using checked intervals for its derivative denominators. -/
def asin (p n : ℕ) (a : Jet) : Option Jet :=
  (Interval.asin p n a.v).bind fun v ↦
    let q := Interval.sub (Interval.integer p 1) (Interval.sq p a.v)
    let r := Interval.sqrt p q
    if q.positiveCheck && r.invCheck then
      let d := Interval.inv p r
      some (comp p a v d (Interval.mul p a.v (Interval.mul p d (Interval.sq p d))))
    else none

/-- Enclose the arccosine jet by subtracting the arcsine jet from the π/2 enclosure. -/
def acos (p n : ℕ) (a : Jet) : Option Jet :=
  (Interval.pi p n).bind fun P ↦
    (asin p n a).map fun v ↦ sub (const p (Interval.mul p (Interval.rational p 1 2) P)) v

end BlaschkeLebesgue.Certificates.FixedPoint.Jet
