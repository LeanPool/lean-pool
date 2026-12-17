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

@[expose] def larger (x y : Frac) : Frac := if x.le y then y else x

@[expose] def pFactor (h : Frac) := 1 + 1 / (1-2*h/5)

structure Trial where
  gain : Frac
  loss : Frac
  offset : Frac
  credit : Frac

@[expose] def affine (R l h a : Frac) (b : Line) : Trial :=
  let d := R*l*(1-h)
  ⟨2*a + d*b.v, a*a*h*(1-l) + d*(b.m+b.v)*pFactor h, a*a*h*h, d*b.m⟩

@[expose] def Trial.eval (p : Trial) (x : Frac) :=
  (p.credit+p.gain*x) - (p.offset+p.loss*x)

@[expose] def tangent (l h y : Frac) := y / (h*(h+(1-l)*y))

@[expose] def step (R l h : Frac) (b c : Line) (y : Frac) : Bool :=
  let a := tangent l h y
  let p := affine R l h a b
  let q := affine R l h a c
  let s := if (p.eval y).le (q.eval y) then q else p
  (y/h).le (s.eval y) && s.gain.le s.loss

@[expose] def tick (u : ℕ) : Frac := ⟨u,2^21,by decide⟩

@[expose] def search (f : Frac → Bool) : ℕ → ℕ → Frac
  | 0, u => tick u
  | k+1, u =>
    let mid := u + 2^k
    search f k (if f (tick mid) then mid else u)

@[expose] def scoreAt (R l h : Frac) (b c : Line) (y : Frac) : Frac :=
  let a := tangent l h y
  let p := affine R l h a b
  let q := affine R l h a c
  let left := larger ((p.eval 0).min (p.eval y)) ((q.eval 0).min (q.eval y))
  let right := larger (y/h) (larger ((p.eval y).min (p.eval 1)) ((q.eval y).min (q.eval 1)))
  left.min right / R

@[expose] def slope (R : Frac) (i : ℕ) :=
  let l := point i
  let h := point (i+1)
  let b := candidate i 0
  let c := candidate i 1
  let y := search (step R l h b c) 21 0
  scoreAt R l h b c y

@[expose] def units : ℕ := 10^8
@[expose] def ticks (R : Frac) (i : ℕ) :=
  let x := slope R i
  x.num * units / x.den

@[expose] def chunk (R : Frac) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => chunk R start k + ticks R (start+k)

end Lieb.Information
