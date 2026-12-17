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

@[expose] def coord (j : ℕ) : Frac := ⟨j*j,12800,by decide⟩

@[expose] def Cell.test (c : Cell) (b H : Frac) :=
  H.le c.t && ((1 - c.t + c.t*b)*H).le (c.t*(1-c.t) + c.l*H*(c.t-H))

/-- The search is untrusted. We test the final value again. -/
@[expose] def search (A C E F G : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let v := search A C E F G k
    let h := v + 2^(16-k)
    if h*G ≤ F ∧ A*h ≤ C+E*h*(F-h*G) then h else v

@[expose] def Cell.trial (c : Cell) (b : Frac) : Frac :=
  let t := c.t.num
  let m := c.t.den
  let A := ((m-t)*b.den+t*b.num)*m*131072*c.l.den
  let C := t*(m-t)*b.den*131072*131072*c.l.den
  let E := c.l.num*m*b.den
  ⟨search A C E (t*131072) m 17,131072,by decide⟩

@[expose] def radius (x y z : Frac) :=
  if (y-x).le (z-y) then z-y else y-x

structure Diff where
  p : ℕ
  q : ℕ

@[expose] def truncate (x : Frac) := 1000000000*x.num/x.den

@[expose] def Cell.error (c : Cell) (a b H : Frac) : Diff :=
  let X := H+c.s*a
  let Y := c.B+c.s
  let J := radius X Y (H+c.s*b)
  ⟨truncate X, truncate (Y + c.U*(J*J)/(1-c.t+c.t*a+c.U*H))+1⟩

@[expose] def remaining (j : ℕ) : Frac := ⟨102400-j*j,12800,by decide⟩

@[expose] def Diff.term (d : Diff) (j weight : ℕ) : Diff :=
  let x := remaining j
  ⟨d.p * (weight*x.down.num), d.q * (weight*x.up.num)⟩

@[expose] def Diff.flip (d : Diff) : Diff := ⟨d.q,d.p⟩
@[expose] def Diff.add (d e : Diff) : Diff := ⟨d.p+e.p,d.q+e.q⟩
@[expose] def Diff.ok (d : Diff) := decide (d.q ≤ d.p)

@[expose] def Diff.entry (d : Diff) (j : ℕ) (w : ℕ → ℕ) : Diff :=
  (d.term j (w j)).add (d.flip.term (j+1) (w (j+1)))

@[expose] def plain (_ : ℕ) := 12800
@[expose] def first (j : ℕ) := 12800+j*j

structure State where
  ok : Bool
  mass : Diff
  tail : Diff

@[expose] def Cell.scan (c : Cell) : ℕ → State
  | 0 => ⟨true,⟨0,0⟩,⟨0,0⟩⟩
  | k+1 =>
    let j := 320-(k+1)
    let old := c.scan k
    let H := c.trial (coord (j+1))
    let d := c.error (coord j) (coord (j+1)) H
    let tail := (d.entry j first).add old.tail
    ⟨old.ok && c.test (coord (j+1)) H && tail.ok, (d.entry j plain).add old.mass, tail⟩

@[expose] def Cell.pass (c : Cell) :=
  let z := c.scan 320
  z.ok && z.mass.ok

@[expose] def endpoint (i : ℕ) : Frac := ⟨i,20,by decide⟩

@[expose] def poly (u : Frac) : Frac :=
  (⟨303,1000,by decide⟩ + (⟨21,1000,by decide⟩ : Frac)*u)*u

@[expose] def row (i : ℕ) : Cell :=
  let U := endpoint (i+1)
  let x := ((poly U).up-1)/U
  ⟨endpoint i,U,⟨24600+398*i-i*i,40000,by decide⟩,
    ⟨4040+77*i,20000,by decide⟩,⟨100000*x.num/x.den+1,100000,by decide⟩⟩

end Lieb.Shift
