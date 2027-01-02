/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Chart
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.API
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Sector

/-! # Haze -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {ι : Type} [Fintype ι]
variable {α : Type} {p : Nat.Primes}

/-- Weak sector confinement on a world. -/
def HazeAt (a : Chart S ι) (K : Sector ι) (w : World S p α) (x : α → ℤ) : Prop :=
  ∀ (U : Set (Space ι)), IsCell U → HBd U →
    (∀ q ∈ closure U, mom ι q ∉ K.cone) →
      w.proj (frame a) U (fun y => x y) = 0

/-- Weak sector confinement. Additive; we don't require closure
under arbitrary functions. Includes the band near zero. -/
def Haze (a : Chart S ι) (K : Sector ι) {F : Type} [Field F] [NumberField F]
    {P : Setup F S} (d : Desk P α) (x : α → ℤ) : Prop :=
  ∀ v, HazeAt a K (d.world v) x

end OAI.NumberTheory.EllipticRank.ANG
