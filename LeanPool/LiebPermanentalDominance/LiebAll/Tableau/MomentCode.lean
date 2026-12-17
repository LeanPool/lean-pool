/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentData
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Short
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.WideMachine

/-!
# Fixed-point initial intervals

Use unreduced fractions for the few scalar operations preceding the
character recursion. The auxiliary slope is checked by two cross products.
-/

public section

namespace Lieb.Tableau
namespace Machine

open LiebAll.Cycles.Bands

/-- Signed fraction with positive denominator. -/
structure Frac where
  /-- The signed numerator of the rational interval endpoint. -/
  num : ℤ
  /-- The positive denominator of the rational interval endpoint. -/
  den : ℕ
  pos : 0 < den

namespace Frac

/-- Constructs an endpoint from a natural numerator and denominator, using zero for a zero
denominator. -/
@[expose] def ofPair (v : ℕ × ℕ) : Frac :=
  if h : 0 < v.2 then ⟨v.1, v.2, h⟩ else ⟨0, 1, Nat.one_pos⟩

/-- Embeds an integer as a fraction with denominator one. -/
@[expose] def ofInt (x : ℤ) : Frac := ⟨x, 1, Nat.one_pos⟩
/-- The additive inverse with the same denominator. -/
@[expose] def neg (a : Frac) : Frac := ⟨-a.num, a.den, a.pos⟩
/-- Adds fractions with a common product denominator. -/
@[expose] def add (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.pos b.pos⟩
/-- Multiplies the signed numerators and positive denominators. -/
@[expose] def mul (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩

instance : Add Frac := ⟨add⟩
instance : Neg Frac := ⟨neg⟩
instance : Sub Frac := ⟨fun a b => a + (-b)⟩
instance : Mul Frac := ⟨mul⟩
instance (n : ℕ) : OfNat Frac n := ⟨ofInt n⟩

/-- Tests the rational order by cross multiplication. -/
@[expose] def le (a b : Frac) : Bool := decide (a.num * b.den ≤ b.num * a.den)
/-- The lesser of two rational endpoints. -/
@[expose] def lower (a b : Frac) := if a.le b then a else b
/-- The greater of two rational endpoints. -/
@[expose] def upper (a b : Frac) := if a.le b then b else a

/-- Rounds an endpoint down to the common interval scale. -/
@[expose] def floor (a : Frac) : ℤ := (Box.scale * a.num) / a.den
/-- Creates an interval by rounding both rational endpoints outwards. -/
@[expose] def box (a b : Frac) : Box := ⟨a.floor, -(-b).floor⟩

end Frac

namespace Data

open Frac

/-- Decodes the selected chord slope in units of one trillionth. -/
@[expose] def slope (c : ℕ) := ofPair (c, 10^12)

/-- Checks the exact inequalities for the chord bound at the chosen slope. -/
@[expose] def chord (d : Data) (c : ℕ) : Bool :=
  let a := ofPair d.a
  let s := slope c
  let b := 1 + s*a*a
  !(le 2 a) && le 4 ((4-a*a)*b*b) && le (b*b) (4*s*(b+1))

/-- The upper bound on the second moment obtained from the smaller of two estimates. -/
@[expose] def second (d : Data) : Frac :=
  lower (ofPair d.a * ofPair d.first)
    (3 * ofPair d.U - ofPair (1,2) + ofPair (1,2*d.lo))

/-- The input moment intervals constructed from the selected chord and shape bounds. -/
@[expose] def moments (d : Data) (c : ℕ) (j : ℕ) : Box :=
  let a := ofPair d.a
  let e := ofPair d.first
  let f := ofPair d.last
  let B := d.second
  let top := 1 + slope c * B
  match j with
  | 0 => box 1 1
  | 1 => box f e
  | 2 => box (f*f-1) (B-1)
  | 3 => box (upper (-top) (upper (-(ofPair (109,100))) (-2*e)))
      (lower top (lower (a*B-2*f) (upper ((a*a-2)*e) ((a*a-2)*f))))
  | _ => box (-top) top

/-- Packages the order range and the chord-dependent moment intervals for the machine. -/
@[expose] def machine (d : Data) (c : ℕ) : Input := ⟨d.lo, d.hi, d.moments c⟩

/-- Verifies the chosen chord and the resulting character coefficient bounds on a support cell. -/
@[expose] def test (d : Data) (c : ℕ) (z : Cell) (t : Targets) : Bool :=
  decide (20 ≤ d.lo) && d.chord c &&
    check {z with lo := d.lo, hi := d.hi} t (Wide.read (Wide.loop (d.machine c) 20))

end Data
end Machine

end Lieb.Tableau
