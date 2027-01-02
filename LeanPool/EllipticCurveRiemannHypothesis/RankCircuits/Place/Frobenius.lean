/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.Place
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! # Inertia and Frobenius elements at a finite embedding -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

/-- Unramified at p. -/
def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

/-- The automorphism `σ` moves every `v`-integral element by less than one in norm. -/
def IsInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

/-- The automorphism `σ` is congruent to the `p`-th power map on `v`-integral elements. -/
def IsFrobenius (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

/-- A lift of Frobenius in the Galois case. -/
def frobeniusAt (v : FinEmb K p) : Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

/-- Local contribution to log-root discriminant. -/
def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  -Real.log ‖(discr K : Cp p)‖ / finrank ℚ K

end OAI.NumberTheory.RankCircuits
