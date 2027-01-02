/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Wall
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Basic

/-! # Rectangle decomposition at sites -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
open LitMult AG Space Filter

variable {a : ℕ} {E : Curve}

/-- The diagonal matrix `∑ i, m i • (unitRow (z i))²`. -/
def diagonal (z m : Fin a → ℕ) : HMat ℕ :=
  ∑ i, (m i : ℚ) • (QMat.unitRow (z i)).sq

/-- The decrement width of the coordinate `p.2` at index `z p.1` and thickness `2`. -/
def dec (z : Fin a → ℕ) (p : Fin a × Coord) : HMat ℕ :=
  p.2.width (z p.1) 2

/-- The literal multiplier of the coordinate at `x` and thickness `2`. -/
def sh (E : Curve) (z : Fin a → ℕ) (x : Fin a → Coord → Option KB)
    (p : Fin a × Coord) : LitMult E :=
  p.2.ell E (z p.1) (x p.1 p.2) 2

/-- `P` is the only point of `E` with the coordinate labels `x`. -/
def Site (x : Coord → Option KB) (P : E.Point KB) : Prop :=
  ∀ Q : E.Point KB, (∀ d : Coord, d.label Q = x d) → Q = P

/-- Thickness predicate: `4 * D ^ 2` powers of the local coordinates `zAt (P i)` vanish for each
`i`. -/
def Thick (z : Fin a → ℕ) (P : Fin a → E.Point KB) (D : ℕ)
    {R : LR KB} (w : E.world R) : Prop :=
  ∀ i, E.zAt (P i).toProj (E.projE (z i) w) ^ (4*D^2) = 0

/-- Proposition class: sections of the line vanishing on thick neighborhoods decompose as sums of
multiples of lower-degree sections. -/
class Rectangle : Prop where
  decompose {a : ℕ} {E : Curve} {z m : Fin a → ℕ} {x : Fin a → Coord → Option KB}
    {P : Fin a → E.Point KB} :
    Function.Injective z → (∀ i, color (z i) = .E) → (∀ i, 10 < m i) →
    (∀ i, Site (x i) (P i)) →
    ∀ᶠ D in divFilter, ∀ f ∈ (E.dLine D (diagonal z m)).sects,
      (∀ {R : LR KB} (w : E.world R), Thick z P D w → f w = 0) →
      ∃ g : Fin a × Coord → E.world.Fn,
        (∀ p, g p ∈ (E.dLine D (diagonal z m - dec z p)).sects) ∧
        f = ∑ p, sh E z x p D * g p

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
