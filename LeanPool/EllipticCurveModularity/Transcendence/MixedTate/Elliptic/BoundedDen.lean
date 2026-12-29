/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion

/-! # Bounded denominators of modular forms (interface) -/

open UpperHalfPlane ModularForm CongruenceSubgroup

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- A modular form on Γ₁ with algebraic q-expansion has bounded denominators. -/
class BoundedDen : Prop where
  bounded {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k)
      (halg : ∀ n, (qExpansion 1 f).coeff n ∈ qbar) :
    ∃ D : ℕ, 0 < D ∧ ∀ n, IsIntegral ℤ ((D : ℂ) * (qExpansion 1 f).coeff n)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
