/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Chain
public import LeanPool.OrdinaryChowla.Law.Band

/-! # Terminal input at fixed powers of the logarithm

Only one dyadic interval of starts, a fixed number J of ordered
prime factors and a saving of one factor of log log x are required.
-/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- Size, spacing and mass conditions for the two prime families at the terminal scale. -/
structure TerminalWindow (x : ℝ) (P Q h : ℕ) (S : Finset ℕ)
    (a B₀ B C₁ : ℝ) : Prop where
  large : 1 < x
  scale : 1 ≤ R x
  posP : 2 ≤ P
  posQ : 2 ≤ Q
  lowerP : a * R x ≤ Real.log P
  upperP : Real.log P ≤ R x
  lowerQ : B₀ * R x ≤ Real.log Q
  upperQ : Real.log Q ≤ B * R x
  length : Q ^ 20 ≤ h
  upper : Real.log h ≤ C₁ * R x
  primes : S ⊆ Law.primes P
  massP : 1 / (R x) ^ 5 ≤ mass S
  massQ : 1 / (R x) ^ 5 ≤ mass (Law.primes Q)

/-- A single local estimate on the starts in [x,2x). -/
def OnDyadic (W : Waves) (f : Word) (x : ℝ) (h : ℕ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ u ∈ points x (2 * x), 0 ≤ M u) ∧
    (∀ u ∈ points x (2 * x), Sliding.Envelope W f u h (M u)) ∧
    ∑ u ∈ points x (2 * x), M u ≤ x * h * (1 / R x)

/-- The upper exponent for the length may depend on J. -/
def Marked (W : Waves) : Prop :=
  ∃ B₀ : ℝ, 2 ≤ B₀ ∧ ∀ a B : ℝ, 0 < a → B₀ ≤ B →
    ∀ᶠ J : ℕ in atTop, ∀ C₁ : ℝ, 0 < C₁ →
      ∀ᶠ x : ℝ in atTop, ∀ (P Q h : ℕ) (S : Finset ℕ),
        TerminalWindow x P Q h S a B₀ B C₁ →
        OnDyadic W (fun n => (F S (mark (Law.primes Q)) J n : ℂ)) x h

end Chowla.Ladder
