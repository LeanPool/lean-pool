/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.CarryBridge

public section

/-!
# Integer recurrences, scaled errors and grid hits

Integer version of the return-window argument.
Throughout this file intervals have inclusive, absolute endpoints.
-/
namespace ReturnWindow
open CarryBridge

/-- A grid hit at `i` means `|q * seq i - i * r| <= q * K` for some integer `r` in `[0, q]`. -/
@[expose] def Near (q K i : Int) : Prop :=
  ∃ r : Int, 0 ≤ r ∧ r ≤ q ∧
    -(q*K) ≤ q*seq i - i*r ∧ q*seq i - i*r ≤ q*K

/-- Every value of `f` on the closed interval from `s` to `t` lies between `-K` and `K`. -/
@[expose] def Bounded (s t K : Int) (f : Int → Int) : Prop :=
  ∀ i, s ≤ i → i ≤ t → -K ≤ f i ∧ f i ≤ K

/-- Each triple in the interval satisfies `f i + f (i + 1) - f (i + 2) = g i`. -/
@[expose] def Rec (s t : Int) (f g : Int → Int) : Prop :=
  ∀ i, s ≤ i → i+2 ≤ t → f i + f (i+1) - f (i+2) = g i

/-- The carry for the update at index `i + 2`, scaled by `D`. -/
@[expose] def carry (D i : Int) : Int := D * bit (i+2)

/-- The signed error `D * seq i - i * z i` for a slope with numerator `z i`. -/
@[expose] def err (D : Int) (z : Int → Int) (i : Int) : Int := D * seq i - i*z i

/-- At every grid hit in the interval, `q * z i` is divisible by `D`. -/
@[expose] def Grid (s t D q K : Int) (z : Int → Int) : Prop :=
  ∀ i, s ≤ i → i ≤ t → Near q K i → D ∣ q*z i

/-- All slope numerators in the interval lie in the closed range from zero to `D`. -/
@[expose] def Band (s t D : Int) (z : Int → Int) : Prop :=
  ∀ i, s ≤ i → i ≤ t → 0 ≤ z i ∧ z i ≤ D

/-- For `s <= i` and `i + p <= t`, the values at `i` and `i + p` agree modulo `D`. -/
@[expose] def ModPeriod (s t D p : Int) (z : Int → Int) : Prop :=
  ∀ i, s ≤ i → i+p ≤ t → D ∣ z (i+p) - z i

/-- A scaled interpolation on a closed interval with bounds on its slopes and errors. -/
structure Frame (s t D q K : Int) (z : Int → Int) : Prop where
  /-- The interval starts at or after the first modular update. -/
  s2 : 2 ≤ s
  /-- The right endpoint lies strictly after the left endpoint. -/
  st : s < t
  /-- The scale factor is positive. -/
  pos : 0 < D
  /-- The grid denominator is positive. -/
  qpos : 0 < q
  /-- The permitted distance from the grid is nonnegative. -/
  kn : 0 ≤ K
  /-- The slope numerators satisfy the recurrence with the scaled carry at each update. -/
  recZ : Rec s t z (carry D)
  /-- Each slope numerator is between zero and the scale factor, inclusive. -/
  band : Band s t D z
  /-- The absolute scaled error is at most `(2 * K + 9) * D` throughout the interval. -/
  small : Bounded s t ((2*K+9)*D) (err D z)
  /-- The interpolated slope belongs to the grid at each hit. -/
  grid : Grid s t D q K z

/-- A strictly increasing list of grid hits in the closed interval, possibly omitting some hits. -/
@[expose] def HitList (s t q K : Int) (xs : List Int) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ i ∈ xs, s ≤ i ∧ i ≤ t ∧ Near q K i

end ReturnWindow
