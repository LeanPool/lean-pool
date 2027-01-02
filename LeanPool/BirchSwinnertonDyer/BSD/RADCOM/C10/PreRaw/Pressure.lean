/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.PressureDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Replay

/-! # Replay and freezing of interval pressures -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Transfer
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

variable {G : Sheet} [G.Length]

section replay

/-- The data that `h` and `v` are full on `X`, agree in pressure on visible targets and admit a
replay. -/
structure Replays (X : G.Ob) (h v : Deg G.Cut ℝ) (vis out : G.Cut → Prop) : Prop where
  full_h : h.FullOn X.full
  full_v : v.FullOn X.full
  le {U} : vis U → U ≤ X.full
  sup {U V} : vis U → vis V → vis (U ⊔ V)
  inf {U V} : vis U → vis V → vis (U ⊓ V)
  agree {ι : Type} [Fintype ι] {p : Pens ι G.Cut} :
    p.Nonneg → (∀ i, vis (p.tgt i)) → ∀ t, h.P p t = v.P p t
  replay : Replay vis out h v

/-- The property that every visible regular interval has the prefix distance property between `h`
and `v`. -/
def ReplayInside (h v : Deg G.Cut ℝ) (vis out : G.Cut → Prop) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → vis a → vis b → h.Reg a → h.Reg b → v.Reg a → v.Reg b →
    h.PrefixDistance v vis out a b

end replay

section freeze
variable [G.Tensor] [G.Rectangle]

/-- The pullback along `f` of `x * b₂ ⊔ a₂ * b₁`. -/
def strip (f : G.Arr) (a₂ b₁ b₂ : G.Cut) (x : G.Cut) : G.Cut :=
  f.comap (x * b₂ ⊔ a₂ * b₁)

/-- The data that along the isomorphism `f` the joint degree `g` on a rectangle freezes to the
degree `d` on the left factor. -/
structure Freezes (X Y Z : G.Ob) (f : G.Arr)
    (d : Deg G.Cut ℝ) (r : G.Cut → Prop) (g : Deg G.Cut ℝ) : Prop where
  peel : f :ₒ Z ⟶ X * Y
  iso : f.Iso
  left : d.Weak
  left_top : d.Reg X.full
  left_le {a} : d.Reg a → a ≤ X.full
  right_bot : r ⊥
  right_top : r Y.full
  right_le {b} : r b → b ≤ Y.full
  joint : g.Weak
  joint_top : g.Reg Z.full
  joint_le {c} : g.Reg c → c ≤ Z.full
  rect {a b} : d.Reg a → r b →
    g.Reg (f.comap (a * b)) ∧ g.deg (f.comap (a * b)) = d.deg a * len b
  strips {a₁ a₂ b₁ b₂} :
    a₁ ≤ a₂ → b₁ ≤ b₂ → d.Reg a₁ → d.Reg a₂ → r b₁ → r b₂ →
    g.Reg (strip f a₂ b₁ b₂ a₁) ∧
    g.deg (strip f a₂ b₁ b₂ a₁) = d.deg a₂ * len b₁ + d.deg a₁ * (len b₂ - len b₁)
  pressure {ι : Type} [Fintype ι] {p : Pens ι G.Cut} :
    p.Nonneg → (∀ i, d.Reg (p.tgt i)) → ∀ t,
    g.P (p.map (fun x => f.comap (x * Y.full))) t = d.P p t * Y.rk

/-- The property that pressure of `g` between strips equals pressure of `d` between `a₁` and `a₂`
for penalties supported there. -/
def FreezesInside (f : G.Arr) (d : Deg G.Cut ℝ) (r : G.Cut → Prop)
    (g : Deg G.Cut ℝ) : Prop :=
  ∀ ⦃a₁ a₂ b₁ b₂⦄,
    a₁ ≤ a₂ → b₁ ≤ b₂ → d.Reg a₁ → d.Reg a₂ → r b₁ → r b₂ →
    ∀ {ι : Type} [Fintype ι] {p : Pens ι G.Cut},
    p.Nonneg → (∀ i, d.Reg (p.tgt i)) → (∀ i, p.tgt i ∈ Icc a₁ a₂) → ∀ t,
    g.PBetween (strip f a₂ b₁ b₂ a₁) (f.comap (a₂ * b₂))
      (p.map (strip f a₂ b₁ b₂)) t =
    d.PBetween a₁ a₂ p t * (len b₂ - len b₁)

end freeze

/-- The hypothesis that replays give `ReplayInside` and freezes give `FreezesInside`. -/
class IntervalTheorems : Prop where
  replayInside {G : Sheet} [G.Ab] [G.Length] [G.Complete] {X : G.Ob} {h v vis out} :
    Replays X h v vis out → ReplayInside h v vis out
  freezesInside {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Length]
      [G.Biexact] [G.ProductLength] [G.Complete] {X Y Z : G.Ob} {f d r g} :
    Freezes X Y Z f d r g → FreezesInside f d r g

end OAI.NumberTheory.BSD.RADCOM.C10.Transfer
