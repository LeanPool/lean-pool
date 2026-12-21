/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Paths

/-! # Comparison data before any central correction

All coefficients are in the original variable. The level, the central
correction and the graph will vary during the iteration. The comparison
geometry, the palette and the marked primes are fixed.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

/-- A comparison at the original level and a branch with one extra prime
dilation. The branch records only the positive-degree coefficients. Its
constant may be changed on composing integral horizontal translations. -/
structure Geometry (α ι : Type*) where
  /-- Frame supplying the positions and primes for the comparison geometry. -/
  pos : Frame α
  /-- Radius of the initial comparison. -/
  base : ℝ
  /-- Upper radius for the geometric comparison rules. -/
  limit : ℝ
  /-- Radius enlargement allowed in a descent. -/
  grow : ℝ → ℝ
  base_ge : 1 / 10 ≤ base
  grows : ∀ ⦃C⦄, 0 ≤ C → C ≤ grow C
  monotone : Monotone grow
  /-- A comparison recording both horizontal and central coefficients. -/
  Comp : ℝ → Pt α → Pt α → Hor ι → Coeff → Prop
  degree : ∀ ⦃C u v c D⦄, Comp C u v c D → Degree pos.d D
  location : ∀ ⦃C u v c D⦄, Comp C u v c D → |pos.loc u - pos.loc v| ≤ C * pos.Q
  extend : ∀ ⦃C R u v c D⦄, Comp C u v c D → C ≤ R → Comp R u v c D
  reverse : ∀ ⦃C u v c D⦄, Comp C u v c D → Comp C v u (-c) (-D)
  /-- A branch with its auxiliary prime, horizontal vector and central polynomial. -/
  Branch : ℝ → Pt α → Pt α → ℕ → Hor ι → Coeff → Prop
  /-- Possible horizontal vectors in a branch between the given points. -/
  palette : ℝ → Pt α → Pt α → Finset (Hor ι)
  /-- Upper bound for the number of horizontal colors. -/
  J : ℕ
  /-- Bound for the initial palette. -/
  J₀ : ℕ
  colors : ∀ ⦃C u v a c D⦄, C ≤ limit → Branch C u v a c D → c ∈ palette C u v
  color_cap : ∀ ⦃C⦄, C ≤ limit → ∀ u v, (palette C u v).card ≤ J
  initial_cap : ∀ u v, (palette base u v).card ≤ J₀
  two : ∀ ⦃C⦄ ⦃u v a : Pt α⦄ ⦃c e D B⦄, C ≤ limit →
    u.2 ∈ pos.P → v.2 ∈ pos.P → a.2 ∈ pos.P →
    Comp C u a c D → Comp C v a e B →
    Branch C u v a.2 (c - e) (shift v.2 D - shift u.2 B)
  three : ∀ ⦃C x x' y y' p q r s c e f D B A⦄, C ≤ limit →
    p ∈ pos.P → q ∈ pos.P → r ∈ pos.P → s ∈ pos.P →
    Comp C (x, p) (y, q) c D → Comp C (x', p) (y', q) e B →
    Comp C (x, r) (x', s) f A →
    Branch C (y, r) (y', s) p (f - c + e) (shift q A - shift s D + shift r B)
  descend : ∀ ⦃C u v a b c A B⦄, C ≤ limit → a ∈ pos.P → b ∈ pos.P → a ≠ b →
    Branch C u v a c A → Branch C u v b c B →
    ∃ e D, Comp (grow C) u v e D ∧
      ∀ i : ℕ, 0 < i → i ≤ pos.d → A i = (a : ℤ) ^ i * D i ∧ B i = (b : ℤ) ^ i * D i

/-- The one-time exclusion of horizontal coincidences. Paths are at
the original level, with no reference to any future lifting primes. -/
structure Separation {α ι : Type*} (F : Geometry α ι) where
  /-- Primes exceptional at a given vertex. -/
  bad : α → Finset ℕ
  /-- Central comparison along a path with given endpoint dilations and step count. -/
  Path : ℕ → α → α → ℕ → ℕ → Coeff → Prop
  one : ∀ ⦃x y p q r c A⦄, p ∈ F.pos.P → q ∈ F.pos.P → r ∈ F.pos.P →
    F.Comp F.limit (x, p) (y, q) c A → Path 1 x y (q * r) (p * r) (shift r A)
  append : ∀ ⦃n x y z a b d A B⦄, n ≤ 2 → Path n x y a b A → Path 1 y z b d B →
    Path (n + 1) x z a d (A + B)
  unique : ∀ ⦃n x y p q b A B⦄, n ≤ 3 → p ∈ F.pos.P → q ∈ F.pos.P →
    p ∉ bad x → q ∉ bad x → Path 1 x y (p * q) b A → Path n x y (p * q) b B →
    ∀ i : ℕ, 0 < i → i ≤ F.pos.d → A i = B i

namespace Geometry
variable {α ι : Type*} (F : Geometry α ι)

/-- Graph input in the original coordinates. -/
def Respects (E : Edges α) : Prop :=
  F.pos.Respects E ∧ ∀ ⦃x y p q⦄, (p, q) ∈ E x y → ∃ c A, F.Comp F.base (x, p) (y, q) c A

/-- The physical, unscaled congruence on every retained edge. -/
def Corrects (E : Edges α) (m : ℕ) (τ : α → Coeff) : Prop :=
  (∀ x, Degree F.pos.d (τ x)) ∧ ∀ ⦃x y p q⦄, (p, q) ∈ E x y →
    ∀ ⦃c A⦄, F.Comp F.base (x, p) (y, q) c A →
      Level F.pos.d m (A + shift q (τ x) - shift p (τ y))

end Geometry
end Chowla.CentralLift
