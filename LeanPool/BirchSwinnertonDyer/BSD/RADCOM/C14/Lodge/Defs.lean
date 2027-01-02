/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Param
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Fee.Defs

/-! # Lodges, tags and winning prices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

/-- Inputs to a comparison rule. -/
structure Offer {W : Coh} [W.Metric] {R : Type*} (rel : Setoid R)
    (A : W.C.Ob) (x : R → W.G.Back.NFlag) : Prop where
  register : W.Register A
  test (r) : W.TestF A (x r)
  invariant {r s} : rel.r r s → x r = x s

/-- Centered, bounded inputs. -/
structure Bid {W : Coh} [W.Metric] {R : Type*} (rel : Setoid R)
    (A : W.C.Ob) (x : R → W.G.Back.NFlag) (M : ℝ) : Prop extends Offer rel A x where
  mean (r) : (x r).mean = 0
  cap (r) : (x r).InCap (-M) M

/-- A comparison rule. -/
structure Price (W : Coh) [W.Metric] (R : Type*) where
  /-- The auxiliary object of the comparison rule. -/
  aux : W.C.Ob
  /-- The evaluation combining an object and a family of flags into one flag. -/
  eval : W.C.Ob → (R → W.G.Back.NFlag) → W.G.Back.NFlag

namespace Price
variable {W : Coh} [W.Metric] {R : Type*} [Fintype R] (P : Price W R)

/-- Conditions on a price function: register, test flags, mean, monotonicity, shift-equivariance and
action properties. -/
structure Good (rel : Setoid R) : Prop where
  register : W.Register P.aux
  test {A x} : Offer rel A x → W.TestF (P.aux * A) (P.eval A x)
  mean {A x} : Offer rel A x → (P.eval A x).mean = 𝔼 r, (x r).mean
  mono {A x y} : Offer rel A x → Offer rel A y → (∀ r, x r ≤ y r) →
    P.eval A x ≤ P.eval A y
  shift {A x} (t : ℝ) : Offer rel A x →
    P.eval A (fun r => (x r).shift t) = (P.eval A x).shift t
  act {A x B} {f : W.C.Back.Arr} : Offer rel A x → W.Register B →
    f :ₒ A.back ⟶ B.back → f.Iso →
    P.eval B (fun r => (W.Harr f).act (x r)) =
      ((W.H P.aux).id * W.Harr f).act (P.eval A x)
  tensor {A x B y} : Offer rel A x → W.Register B → W.TestF B y →
    P.eval (A * B) (fun r => x r * y) = P.eval A x * y

end Price

/-- A lodge: an equivalence relation `rel` on `R`, packet and separator objects, moves `g r`, a cut
`X` and a sector family `Z`. -/
structure Lodge (W : Coh) (R : Type*) where
  /-- The equivalence relation on `R`. -/
  rel : Setoid R
  /-- The packet object of the lodge. -/
  pkt : W.C.Ob
  /-- The separator object of the lodge. -/
  sep : W.C.Ob
  /-- The move attached to each element of `R`. -/
  g : R → W.C.Back.Arr
  /-- The backward cut of the lodge. -/
  X : W.G.Back.Cut
  /-- The sector family of the lodge. -/
  Z : Sector W R

namespace Lodge
variable {W : Coh} {R : Type*} (L : Lodge W R)

/-- The generic arrow of the move `L.g r`. -/
def shift (r : R) : W.G.Back.Arr := W.Harr (L.g r)

/-- The shift by `r` tensored with the identity of `W.H A`. -/
def atShift (A : W.C.Ob) (r : R) : W.G.Back.Arr := (W.H A).id * L.shift r

/-- Conditions on a lodge at a place: registers, regularity, moves are isomorphisms, with `g 0 = id`
and `g (r + s) = g r ⊚ g s`. -/
structure Good [Fintype R] [AddCommGroup R] (v : W.Place) : Prop where
  pkt : W.Register L.pkt
  sep : W.Register L.sep
  regular : W.Regular L.sep L.X
  even : L.Z.Even
  here : L.Z.Here v
  on (r) : L.g r :ₒ (L.pkt * L.sep).back ⟶ (L.pkt * L.sep).back
  iso (r) : (L.g r).Iso
  zero : L.g 0 = (L.pkt * L.sep).back.id
  add (r s) : L.g (r+s) = L.g r ⊚ L.g s

variable [W.Metric]

/-- The normalized flag on the separator with indicator the cut `L.X`. -/
def flag : W.G.Back.NFlag := (W.H L.sep).indic L.X

/-- Tag conditions: flags `H r` are fixed by all shifts and moved by `r` by at most `ρ` on the
product with the lodge flag. -/
structure Tags (p : Param) (ρ : ℝ) (H : R → W.G.Back.NFlag) : Prop
    extends Bid L.rel L.pkt H (p.L ^ 2) where
  fixed (r s) : (L.shift s).act ((H r).rr (W.H L.sep)) = (H r).rr (W.H L.sep)
  motion (r) :
    let y := ((p.L/2) • H r) * L.flag
    ((L.shift r).act y).d₁ y ≤ ρ

variable [Fintype R]

/-- The sector price at time `T` of the family of shifted products of `x` with the lodge flag over
`A * L.pkt * L.sep`. -/
def due (v : W.Place) (T : ℝ) (A : W.C.Ob) (x : W.G.Back.NFlag) : ℝ :=
  L.Z.priceF v T (A * L.pkt * L.sep)
    (fun r => (L.atShift A r).act (x * L.flag))

/-- For all tag families `H` and positive finite score sets there is a good price making the due of
every bid at most `err`. -/
def WinPrice (p : Param) (v : W.Place) (b ρ err : ℝ) : Prop :=
  ∀ (H : R → W.G.Back.NFlag), L.Tags p ρ H →
    ∀ (s : Finset ℝ), s.Nonempty → (∀ c ∈ s, 0 < c) →
    ∀ M : ℝ, 0 ≤ M →
    ∃ P : Price W R, P.Good L.rel ∧
      ∀ c ∈ s, ∀ A x, Bid L.rel A x M →
        L.due v p.T (P.aux * A)
          ((p.P * p.alpha / (b*c)) •
            P.eval (A * L.pkt) (fun r => x r * (c • H r))) ≤ err

end Lodge
end OAI.NumberTheory.BSD.RADCOM.C14
