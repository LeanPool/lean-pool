/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Lines

/-! # Selecting a tangent and checking both sides of the contact point

The bisection is only a heuristic. The bound uses the values at both
ends of both intervals for the resulting pair of affine functions.
-/

public section
namespace Lieb.Information
open Scalar

/-- Chooses the larger rational value using cross-multiplied order. -/
@[expose] def larger (x y : Frac) : Frac := if x.le y then y else x

/-- The rational-code form of the interpolation penalty. -/
@[expose] def pFactor (h : Frac) := 1 + 1 / (1-2*h/5)

/-- The positive and negative affine contributions used in a tangent-based bound. -/
structure Trial where
  /-- The slope of the positive contribution. -/
  gain : Frac
  /-- The slope of the loss contribution. -/
  loss : Frac
  /-- The constant loss term. -/
  offset : Frac
  /-- The constant positive term. -/
  credit : Frac

/-- Builds the affine comparison from a trial tangent parameter and a line. -/
@[expose] def affine (R l h a : Frac) (b : Line) : Trial :=
  let d := R*l*(1-h)
  ⟨2*a + d*b.v, a*a*h*(1-l) + d*(b.m+b.v)*pFactor h, a*a*h*h, d*b.m⟩

/-- Evaluates the net gain of the affine comparison at x. -/
@[expose] def Trial.eval (p : Trial) (x : Frac) :=
  (p.credit+p.gain*x) - (p.offset+p.loss*x)

/-- The tangent parameter selected at y for a grid interval. -/
@[expose] def tangent (l h y : Frac) := y / (h*(h+(1-l)*y))

/-- Checks the affine comparison against the neighboring lines at the trial point. -/
@[expose] def step (R l h : Frac) (b c : Line) (y : Frac) : Bool :=
  let a := tangent l h y
  let p := affine R l h a b
  let q := affine R l h a c
  let s := if (p.eval y).le (q.eval y) then q else p
  (y/h).le (s.eval y) && s.gain.le s.loss

/-- Decodes an integer trial point in units of 2 to the power −21. -/
@[expose] def tick (u : ℕ) : Frac := ⟨u,2^21,by decide⟩

/-- Binary refinement of the trial threshold using an exact Boolean predicate. -/
@[expose] def search (f : Frac → Bool) : ℕ → ℕ → Frac
  | 0, u => tick u
  | k+1, u =>
    let mid := u + 2^k
    search f k (if f (tick mid) then mid else u)

/-- The score of a trial point in the affine information comparison. -/
@[expose] def scoreAt (R l h : Frac) (b c : Line) (y : Frac) : Frac :=
  let a := tangent l h y
  let p := affine R l h a b
  let q := affine R l h a c
  let left := larger ((p.eval 0).min (p.eval y)) ((q.eval 0).min (q.eval y))
  let right := larger (y/h) (larger ((p.eval y).min (p.eval 1)) ((q.eval y).min (q.eval 1)))
  left.min right / R

/-- The rational contribution from the interval between adjacent grid points. -/
@[expose] def slope (R : Frac) (i : ℕ) :=
  let l := point i
  let h := point (i+1)
  let b := candidate i 0
  let c := candidate i 1
  let y := search (step R l h b c) 21 0
  scoreAt R l h b c y

/-- The integer scale for aggregating the rounded information bounds. -/
@[expose] def units : ℕ := 10^8
/-- The interval contribution rounded down to an integer in the common scale. -/
@[expose] def ticks (R : Frac) (i : ℕ) :=
  let x := slope R i
  x.num * units / x.den

/-- The sum of the rounded contributions from consecutive grid intervals. -/
@[expose] def chunk (R : Frac) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => chunk R start k + ticks R (start+k)

end Lieb.Information
