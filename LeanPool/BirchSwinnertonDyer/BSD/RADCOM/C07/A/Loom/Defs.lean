/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.RFDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Net

/-!
# Looms

Vertical × horizontal setup for mixed nets. This module is definitions only,
independent of the constructions of vertical and horizontal packets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones
open OAI.NumberTheory.HeckeWeil.AR

/-- Weft and warp: a vertical RF with packets, and a horizontal object
with packets. -/
@[ext] structure Loom (W : Coh) (Λ : Type*) where
  /-- The vertical RF of the loom. -/
  R : W.C.RF
  /-- The cuts forming the packets of the vertical RF. -/
  packY : ℕ → Box → ℝ → Λ → ℝ → W.G.Cut
  /-- The horizontal object of the loom. -/
  Z : W.C.Ob
  /-- The cuts forming the packets of the horizontal object. -/
  packZ : ℕ → Λ → ℝ → W.G.Cut

namespace Loom
variable {W : Coh} {Λ : Type*} (l : Loom W Λ)

/-- The tensor product of the restriction-family object `S B w` with `Z`. -/
def obj (B : Box) (w : ℝ) : W.C.Ob :=
  l.R.S B w * l.Z

/-- Generic net on tensor product. Box kernels from RF restriction.
Cylinder packets. -/
def net (B : Box) (w : ℝ) : Net Λ W.G.Cut where
  lo := ⊥
  hi := (W.η.ob (l.obj B w)).full
  box A := (W.η.arr (l.R.res B A w)).ker * (W.η.ob l.Z).full
  y i g d := l.packY i B w g d * (W.η.ob l.Z).full
  z i g d := (W.η.ob (l.R.S B w)).full * l.packZ i g d

variable [W.Here]

/-- The product of the constant `ρ` of the restriction family and the rank of `Z`. -/
def mult : ℝ := l.R.ρ * W.r l.Z

/-- Local net, defined by joint specialization. -/
def locNet (B : Box) (w : ℝ) (p : Nat.Primes) (d : ℝ) : Net Λ W.C.Cut :=
  let n := l.net B w
  let sp := (W.place p).spec d (l.obj B w)
  { lo := ⊥
    hi := ((W.place p).red d (l.obj B w)).full
    box A := sp (n.box A)
    y i g x := sp (n.y i g x)
    z i g x := sp (n.z i g x) }

/-- Net laws through all boxes and widths, also locally. For this predicate
only the net laws are asserted, nothing about `R`, `Z`, or individual packet
systems. -/
structure Law (Ps : GoodSet) (sh : Shape) (m : Pairing Λ) : Prop where
  generic (B : Box) (w : ℝ) : (l.net B w).Law B sh len l.mult m
  loc (B : Box) (w : ℝ) {p : Nat.Primes} {d : ℝ} : p ∈ Ps → 0 ≤ d →
    (l.locNet B w p d).Law B sh W.charge (d * l.mult) m

end Loom
end OAI.NumberTheory.BSD.RADCOM.Cones
