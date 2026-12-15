/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Spectral
public import LeanPool.BealConjecture.WindowPrice.Test

/-! # Syntax in the Neutral Substitution development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice

/-- A family of signal pairs with depths, for neutral substitution. -/
structure Signals (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)
    (J : Type) where
  /-- The cut of `Signals`, of type `Cut`. -/
  cut : Cut
  /-- The `y` input of `Signals`, of type `J → X → Fin 2 → 𝓞 K`. -/
  y : J → X → Fin 2 → 𝓞 K
  typed : ∀ j, A.Typed cut.I (y j)
  /-- The `t` parameter of `Signals`, of type `J → ℝ`. -/
  t : J → ℝ

namespace Signals

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J : Type} (Y : Signals K A J) (s : Spectral.Input K)

/-- The large condition, expressed by `(∀ j, s.band.width ≤ Y.t j) ∧ (∀ j v, (s.flag v).w / 2 ≤
  Y.t j)`. -/
def Large : Prop :=
  (∀ j, s.band.width ≤ Y.t j) ∧ (∀ j v, (s.flag v).w / 2 ≤ Y.t j)

/-- The arg for neutral substitution, given by `Y.cut x a := Y.y j a i typed := (Y.typed
  j).post (fun v => v i) m := 0`. -/
@[simps] def arg (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := Y.y j a i
  typed := (Y.typed j).post (fun v => v i)
  m := 0

/-- The flag arg of type `Tap K A where cut` used in neutral substitution. -/
@[simps] def flagArg (F : Spectral.Flag) (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := ∑ k, (F.mat i k : 𝓞 K) * Y.y j a k
  typed := (Y.typed j).post (fun v => ∑ k, (F.mat i k : 𝓞 K) * v k)
  m := 0

variable [Fintype J]

/-- The exact taps, lowered by a common offset `d`. -/
def taps (d : ℝ) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.arg j i) (Y.t j - d)

/-- The flagged exact taps. -/
def flagTaps (F : Spectral.Flag) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.flagArg F j i)
    (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2))

lemma only_taps (d : ℝ) : (Y.taps d).Taps := by simp [Test.Taps, taps]

lemma flag_only_taps (F : Spectral.Flag) : (Y.flagTaps F).Taps := by simp [Test.Taps, flagTaps]

end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution
