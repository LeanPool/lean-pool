/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Bin
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.LogSeries

/-! # Integer arithmetic for the radial step function -/

public section
namespace Lieb.Shift
open Scalar LiebAll.Cycles

/-- The rational squared-radius grid point associated with index j. -/
@[expose] def coord (j : ℕ) : Frac := ⟨j*j,12800,by decide⟩

/-- Checks a trial value against the rational inequalities at a grid cell. -/
@[expose] def Cell.test (c : Cell) (b H : Frac) :=
  H.le c.t && ((1 - c.t + c.t*b)*H).le (c.t*(1-c.t) + c.l*H*(c.t-H))

/-- The search is untrusted. We test the final value again. -/
@[expose] def search (A C E F G : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let v := search A C E F G k
    let h := v + 2^(16-k)
    if h*G ≤ F ∧ A*h ≤ C+E*h*(F-h*G) then h else v

/-- The rational trial value chosen for a cell and square-radius endpoint. -/
@[expose] def Cell.trial (c : Cell) (b : Frac) : Frac :=
  let t := c.t.num
  let m := c.t.den
  let A := ((m-t)*b.den+t*b.num)*m*131072*c.l.den
  let C := t*(m-t)*b.den*131072*131072*c.l.den
  let E := c.l.num*m*b.den
  ⟨search A C E (t*131072) m 17,131072,by decide⟩

/-- The larger of the two distances from the middle point to the interval endpoints. -/
@[expose] def radius (x y z : Frac) :=
  if (y-x).le (z-y) then z-y else y-x

/-- A signed rounded value stored as positive and negative natural parts. -/
structure Diff where
  /-- The positive part in units of the common rounding scale. -/
  p : ℕ
  /-- The negative part in units of the common rounding scale. -/
  q : ℕ

/-- Rounds a nonnegative rational number down at the common difference scale. -/
@[expose] def truncate (x : Frac) := 1000000000*x.num/x.den

/-- The positive and negative rounded error contributions at the selected cell endpoints. -/
@[expose] def Cell.error (c : Cell) (a b H : Frac) : Diff :=
  let X := H+c.s*a
  let Y := c.B+c.s
  let J := radius X Y (H+c.s*b)
  ⟨truncate X, truncate (Y + c.U*(J*J)/(1-c.t+c.t*a+c.U*H))+1⟩

/-- The complement of the squared-radius grid point in the integration cutoff at eight. -/
@[expose] def remaining (j : ℕ) : Frac := ⟨102400-j*j,12800,by decide⟩

/-- Weights a difference by the grid coefficient and rounded exponential enclosure. -/
@[expose] def Diff.term (d : Diff) (j weight : ℕ) : Diff :=
  let x := remaining j
  ⟨d.p * (weight*x.down.num), d.q * (weight*x.up.num)⟩

/-- Exchanges the positive and negative parts to negate the decoded difference. -/
@[expose] def Diff.flip (d : Diff) : Diff := ⟨d.q,d.p⟩
/-- Adds differences by summing their two parts separately. -/
@[expose] def Diff.add (d e : Diff) : Diff := ⟨d.p+e.p,d.q+e.q⟩
/-- Checks nonnegativity of the decoded difference. -/
@[expose] def Diff.ok (d : Diff) := decide (d.q ≤ d.p)

/-- The weighted difference of the paired endpoint contributions of one integration interval. -/
@[expose] def Diff.entry (d : Diff) (j : ℕ) (w : ℕ → ℕ) : Diff :=
  (d.term j (w j)).add (d.flip.term (j+1) (w (j+1)))

/-- The integer weight for the unweighted integral. -/
@[expose] def plain (_ : ℕ) := 12800
/-- The integer grid weight for the first-moment contribution. -/
@[expose] def first (j : ℕ) := 12800+j*j

/-- The accumulated rounded bounds and validity flag of a radial-grid scan. -/
structure State where
  /-- Whether all cell checks encountered in the scan have passed. -/
  ok : Bool
  /-- The accumulated lower bound on the unweighted defect integral. -/
  mass : Diff
  /-- The accumulated lower bound on the weighted tail contribution. -/
  tail : Diff

/-- Runs the radial-grid checks through the given number of cells. -/
@[expose] def Cell.scan (c : Cell) : ℕ → State
  | 0 => ⟨true,⟨0,0⟩,⟨0,0⟩⟩
  | k+1 =>
    let j := 320-(k+1)
    let old := c.scan k
    let H := c.trial (coord (j+1))
    let d := c.error (coord j) (coord (j+1)) H
    let tail := (d.entry j first).add old.tail
    ⟨old.ok && c.test (coord (j+1)) H && tail.ok, (d.entry j plain).add old.mass, tail⟩

/-- Checks the scan and its mass bound over the full grid. -/
@[expose] def Cell.pass (c : Cell) :=
  let z := c.scan 320
  z.ok && z.mass.ok

/-- The rational endpoint of the ith shift interval. -/
@[expose] def endpoint (i : ℕ) : Frac := ⟨i,20,by decide⟩

/-- The exact quadratic piece of the response bound used to construct a cell. -/
@[expose] def poly (u : Frac) : Frac :=
  (⟨303,1000,by decide⟩ + (⟨21,1000,by decide⟩ : Frac)*u)*u

/-- The affine-bound cell selected for one interval of shifts. -/
@[expose] def row (i : ℕ) : Cell :=
  let U := endpoint (i+1)
  let x := ((poly U).up-1)/U
  ⟨endpoint i,U,⟨24600+398*i-i*i,40000,by decide⟩,
    ⟨4040+77*i,20000,by decide⟩,⟨100000*x.num/x.den+1,100000,by decide⟩⟩

end Lieb.Shift
