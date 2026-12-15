/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Jets.Prism
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Local.Basic
public import Mathlib.RingTheory.WittVector.Teichmuller

/-! # Prism Lift in the Jets development -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open NumberField

/-- Valuation ring of ℂ_[p], with membership defined using the norm. -/
abbrev OC (p : Nat.Primes) := OAI.NumberTheory.Transcendence.Arith.Local.integers ℂ_[p]

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

/-- The lifts data for the local jet construction, with `hp`, `o` among its fields. -/
structure Prism.Lifts (P : Prism p K) : Prop where
  lift (m : ℕ) {A B : Type} [CommRing A] [CommRing B]
    (hp : (p.val : B) = 0) (c : OC p →+* B)
    (o : 𝓞 K →+* A) (f : WittVector p B →+* A) :
    ∃ φ : P.R →+* A, (∀ x, φ (P.of x) = o x) ∧
      ∀ x, P.isTeich x → ∃ z : OC p,
        φ x = f (WittVector.teichmuller p (c z)) ∧
        ∀ σ, P.ev (0, σ) x = (z : ℂ_[p]) ^ (p.val ^ m)

  hom_ext {A : Type} [CommRing A] (hp : IsNilpotent (p.val : A)) (f g : P.R →+* A)
    (ho : ∀ x, f (P.of x) = g (P.of x))
    (ht : ∀ x, P.isTeich x → f x = g x) :
    f = g

/-- The prisms condition, expressed by `∀ p : Nat.Primes, ∃ P : Prism p K, P.Lifts`. -/
def Prisms (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ p : Nat.Primes, ∃ P : Prism p K, P.Lifts

end OAI.NumberTheory.Beal.Jets
