/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Wall
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Local.Grid

/-! # Literal steps and kernel tests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect

open LitMult

/-- A wall shortening datum. -/
structure Step (E : Curve) where
  /-- The row of quaternionic coefficients of the step. -/
  v : QRow ℕ
  /-- The dyadic point of the step. -/
  g : E.dyadic
  /-- The rational number `r` attached to the step. -/
  r : ℚ

namespace Step
variable {E : Curve}

/-- A step `f` on column set `s` is valid if its vector is integral, supported on `s`, nonzero and
has positive depth. -/
structure Valid (f : Step E) (s : Finset ℕ) : Prop where
  integral : f.v.Integral True (fun _ => .E) color
  cols : f.v.Cols s
  ne : f.v ≠ 0
  pos : 0 < f.r

/-- The decrement matrix `f.r • f.v.sq` of a step. -/
def dec (f : Step E) : HMat ℕ := f.r • f.v.sq

/-- The literal multiplicity of the wall given by the vector, point and depth of a step. -/
def m (f : Step E) : LitMult E := wall E .E f.v f.g.val f.r

/-- A column that is integral for the colouring (every index even coloured). -/
def Probe (c : QCol ℕ) : Prop :=
  c.Integral True color (fun _ => .E)

variable {ι : Type}

/-- The steps `h i` are independent: each has a probe column that is nonzero on `h i` and kills all
other `h j`. -/
def Independent (h : ι → Step E) : Prop :=
  ∀ i, ∃ c, Probe c ∧ (h i).v * c ≠ 0 ∧ ∀ j, j ≠ i → (h j).v * c = 0

/-- There is a transverse direction for the first wall.
And a common direction along the first wall transverse to all the others. -/
def Transverse (g : Step E) (h : ι → Step E) : Prop :=
  (∃ c, Probe c ∧ g.v * c ≠ 0) ∧
  ∃ c, Probe c ∧ g.v * c = 0 ∧ ∀ i, (h i).v * c ≠ 0

variable [Fintype ι]

/-- The step `f` is hit by the steps `h`: an integer combination of their vectors and points gives
`f`, with total depth at most `f.r`. -/
structure Hit (f : Step E) (h : ι → Step E) : Prop where
  comb : ∃ a : ι → ℤ,
    (∑ i, a i • (h i).v) = f.v ∧ (∑ i, a i • (h i).g) = f.g
  thick : ∑ i, (h i).r ≤ f.r

/-- A step `f` is hit by pairs `g`, `h i`: integer combinations of `g` and `h i` give it, with total
depth at most `f.r`. -/
structure ManyHit (f g : Step E) (h : ι → Step E) : Prop where
  comb (i) : ∃ a b : ℤ,
    a • g.v + b • (h i).v = f.v ∧ a • g.g + b • (h i).g = f.g
  thick : ∑ i, (g.r + (h i).r) ≤ f.r

end Step

/-- Proposition class of the kernel tests: the rectangle test and its two-generator variant for
images of decrement matrices. -/
class Kernel : Prop where
  /-- Rectangle test. -/
  rectangle {E : Curve} {ι : Type} [Fintype ι] [Nonempty ι]
    {f : Step E} {h : ι → Step E} {s A} (even : ∀ i ∈ s, color i = .E)
    (hf : f.Valid s) (hh : ∀ i, (h i).Valid s)
    (hi : Step.Independent h) (hit : f.Hit h)
    (w : HMat.Width A s) (pd : (A - ∑ i, (h i).dec).PosDefOn s) :
    ImgLE A f.dec f.m (fun i => (h i).dec) (fun i => (h i).m)

  /-- Two-generator test with product generator. -/
  product {E : Curve} {ι : Type} [Fintype ι] [Nonempty ι]
    {f g : Step E} {h : ι → Step E} {s A} (even : ∀ i ∈ s, color i = .E)
    (hf : f.Valid s) (hg : g.Valid s) (hh : ∀ i, (h i).Valid s)
    (hi : g.Transverse h) (hit : f.ManyHit g h)
    (w : HMat.Width A s) (pd : (A - g.dec - ∑ i, (h i).dec).PosDefOn s) :
    ImgLE A f.dec f.m ![g.dec, ∑ i, (h i).dec] ![g.m, ∏ i, (h i).m]

end OAI.NumberTheory.BSD.RADCOM.C14.Detect
