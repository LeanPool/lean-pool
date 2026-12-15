/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Cone.Environment
public import LeanPool.ExtendedRiemannHypothesis.Price.View.Defs

/-! # Power Sensors in the Power Price development -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Beal.PowerPrice

/-- The rig data for the power-price calculation, with `env`, `tap`, `top` among its fields. -/
@[ext] structure Rig (A X : Type) [Field A] {S : Type} (ι : S → Type) where
  /-- The environment of `Rig`, of type `Env X`. -/
  env : Env X
  /-- The tap request of `Rig`, of type `View Plane X`. -/
  tap : View Plane X
  /-- The top level of `Rig`, of type `S → ℝ`. -/
  top : S → ℝ
  /-- The coefficient of `Rig`, of type `∀ s, ι s → X → A`. -/
  coeff : ∀ s, ι s → X → A
  tap_zero : tap.Has 0 id
  integral : ∀ s i x, IsIntegral ℤ (coeff s i x)

namespace Rig

variable {A X S : Type} [Field A] {ι : S → Type} (R : Rig A X ι)

lemma separates : R.tap.Separates :=
  fun _ _ h => R.tap_zero (h 0)

/-- The typed condition, expressed by `∀ s i, R.env.Typed (I s) (R.coeff s i)`. -/
def Typed (I : S → Sector) : Prop :=
  ∀ s i, R.env.Typed (I s) (R.coeff s i)

/-- The rescaling of type `Rig A X ι` used in the power-price calculation. -/
def scale (g : ℝ) : Rig A X ι :=
  { R with
    tap := R.tap.map (g • ·)
    top := fun s => g * R.top s
    tap_zero := fun _ _ h => R.tap_zero (h 0 (smul_zero g)) }

variable [∀ s, Fintype (ι s)] {B C : Type} [CommRing B] [CommRing C]

/-- The input to the power leg of sensor `s`, evaluated in a field (or
polynomial ring) `B`. -/
def signal (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (x : X) : B :=
  ∑ i, z s i * e (R.coeff s i x)

lemma map_signal (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (x : X) (f : B →+* C) :
    f (R.signal e z s x) = R.signal (f.comp e) (fun t i => f (z t i)) s x := by
  simp [signal]

lemma signal_typed {I : S → Sector} (h : R.Typed I)
    (e : A →+* B) (z : ∀ s, ι s → B) (s : S) :
    R.env.Typed (I s) (R.signal e z s) := by
  intro x x' hr
  simp only [signal, h s _ hr]

end Rig
end OAI.NumberTheory.Beal.PowerPrice
