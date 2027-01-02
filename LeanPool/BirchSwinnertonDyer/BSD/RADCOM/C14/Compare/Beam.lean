/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Compare.Prism
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Packets.Defs

/-! # Wings, panes and thin beam geometry -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet C14

namespace Compare

/-- An object together with a family of packet cuts indexed by a label in `Λ` and a real level. -/
structure Wing (W : Coh) (Λ : Type*) where
  /-- The underlying object of the wing. -/
  obj : W.C.Ob
  /-- The packet cut for each label and real level. -/
  pkt : Λ → ℝ → W.G.Back.Cut

/-- The backward-side analogue of a wing: a back object with packet cuts indexed by label and level.
-/
structure Pane (W : Coh) (Λ : Type*) where
  /-- The underlying back object of the pane. -/
  obj : W.C.Back.Ob
  /-- The back packet cut for each label and real level. -/
  pkt : Λ → ℝ → W.C.Back.Cut

variable {W : Coh} {Λ : Type*}

/-- The pane obtained from a wing by reducing its object at height `h` at place `v` and taking bar
cuts of its packets. -/
def Wing.bar (X : Wing W Λ) (v : W.Place) (h : ℝ) : Pane W Λ where
  obj := v.bred h X.obj
  pkt g x := v.bar h X.obj (X.pkt g x)

/-- Very narrow box starting at frequency a. -/
structure Thin (B : Box) (a : ℝ) : Prop where
  lo : B.nuLo = a
  hi : B.nuHi ≤ (1 + 1 / 10^220) * a
  pos : 0 < B.h
  le : B.h ≤ B.ell
  ell : B.ell ≤ 1 / 10^220

variable (V X : Pane W Λ)

/-- The full cut of the product of the objects of `V` and `X`. -/
abbrev whole := (V.obj * X.obj).full
/-- The vertical packet of `V` multiplied by the full horizontal cut of `X`. -/
abbrev lhs (g : Λ) (x : ℝ) := V.pkt g x ⊛ X.obj.full
/-- The full cut of `V` multiplied by the horizontal packet of `X`. -/
abbrev rhs (g : Λ) (x : ℝ) := V.obj.full ⊛ X.pkt g x

/-- The join over labels `g ∈ s` of the products of the packet of `V` at `δ` and that of `X` at
`0.002`. -/
def grid (s : Finset Λ) : W.C.Back.Cut :=
  s.sup fun g => V.pkt g δ ⊛ X.pkt g 0.002

/-- Size condition on a label set for grid generation of the cone. -/
def Enough (s : Finset Λ) : Prop := 3 ≤ (s.card : ℝ) * δ

/-- Local thin cone properties. -/
structure Profile [Zero Λ] (c : W.C.Back.Cut) : Prop where
  /-- Compatible packets. -/
  compat : CompatibleDFans (whole V X) 1 1 (lhs V X) (rhs V X)
  /-- Existence also of an auxiliary cone for this pair. -/
  prism : ∃ d, Prism W.bmass (whole V X) (lhs V X) (rhs V X) d
  /-- Origin rectangle contained in the thin cone. -/
  contains : V.pkt 0 0.00099 ⊛ X.pkt 0 (1/10^8) ≤ c
  /-- Intersection at horizontal origin lies in vertical origin packet. -/
  inf_le : c ⊓ rhs V X 0 (1/10^8) ≤ lhs V X 0 0.00105
  /-- Covered by any large enough grid. -/
  le_grid : ∀ s, Enough s → c ≤ grid V X s

end Compare
open Compare

variable {W : Coh} {E : Curve}

/-- The wing with object `S B w` of the drum and packets `P.pkt B w 0`. -/
def C14.Packets.wing (P : Packets W 1 E) (B : Box) (w : ℝ) : Wing W E.dyadic :=
  ⟨P.D.S B w, P.pkt B w 0⟩

namespace Compare

/-- Thin cone across all widths. -/
structure Beam [W.Here] (P : Packets W 1 E) (B : Box) (X : Wing W E.dyadic) (C : ℝ) where
  /-- The strip of cuts of the beam. -/
  cut : Drum.Strip W
  le (w) : cut w ≤ (W.H (P.D.S B w * X.obj)).full
  rad {u w} : u ≤ w → ((P.D.extend X.obj).del P.D.p B w u).map (cut w) = cut u
  regular : W.Regular (P.D.S B B.mass * X.obj) (cut B.mass)
  cost :
    W.cost (P.D.S B B.mass * X.obj) (cut B.mass) ≤
      C * W.r (P.D.S B B.mass * X.obj)
  profile (w) : ∀ {r : Nat.Primes}, r ∈ P.D.primes → ∀ {h}, 0 < h →
    Profile ((P.wing B w).bar (W.place r) h) (X.bar (W.place r) h)
      ((W.place r).bar h (P.D.S B w * X.obj) (cut w))

end Compare
end OAI.NumberTheory.BSD.RADCOM
