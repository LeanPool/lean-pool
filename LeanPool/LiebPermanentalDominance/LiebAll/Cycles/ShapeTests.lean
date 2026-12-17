/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.WidthTable
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.HookCheck
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Moments
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.MidSelection
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellSelection
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Selection

/-! # Testing the shape estimates at every order and height -/

public section

namespace LiebAll.Cycles.Shape

open Lieb Tableau Machine Bands

/-- Selects the support cell for the finite comparison at the given order and height. -/
@[expose] def cell (n h : ℕ) : Cell :=
  if n ≤ 219 then cellFor n h else (midFor n h).cell

/-- The rational tableau moment data selected by order and height. -/
@[expose] def datum (n h : ℕ) : Data := data (Machine.select n h)

/-- The four short-support shape inequalities with denominators cleared. -/
@[expose] def datumCheck (n h w : ℕ) (d : Data) : Bool :=
  let t := totals n h w h
  decide (d.lo ≤ n ∧ n ≤ d.hi ∧ 0 < d.a.2 ∧ 0 < d.U.2 ∧ 0 < d.first.2 ∧ 0 < d.last.2 ∧
    ((w-1)*d.a.2)^2 ≤ d.a.1^2*n ∧ t.2*d.U.2 ≤ (6:ℤ)*d.U.1*(n:ℤ)^2 ∧
    (t.1*d.first.2)^2 ≤ (d.first.1:ℤ)^2*(n:ℤ)^3 ∧
    (d.last.1*h)^2*n ≤ (d.last.2*(n-h*h))^2)

/-- The shape bounds for the full support recurrence may be weaker
than those used in the short character recurrence. -/
@[expose] def cellCheck (d : Data) (z : Cell) : Bool :=
  decide (d.a.1^2*Cell.scale ≤ z.A*d.a.2^2 ∧ d.U.1*Cell.scale ≤ z.U*d.U.2 ∧
    4*z.G*d.last.2^2 ≤ d.last.1^2*Cell.scale)

/-- Checks the width bound and the support cell's numerical shape conditions. -/
@[expose] def shapeCheck (n h : ℕ) : Bool :=
  let w := Rank.widthBound n h
  let z := cell n h
  let d := datum n h
  if h*h ≤ n ∧ n ≤ h*w then
    datumCheck n h w d && cellCheck d z && hookCheck n h w z.Z Cell.scale
  else true

/-- Checks the small and medium shape bounds over an interval and heights 12 through 22. -/
@[expose] def chunk (lo count : ℕ) : Bool :=
  (List.range count).all fun i => (List.range 11).all fun j => shapeCheck (lo+i) (12+j)

end LiebAll.Cycles.Shape
