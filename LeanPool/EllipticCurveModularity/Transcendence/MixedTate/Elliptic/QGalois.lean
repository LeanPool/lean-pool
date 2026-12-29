/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Arithmetic of q-expansions: interface

A form conjugated on coefficients at infinity is again modular; compatibility
at other cusps includes the cyclotomic twist. We also record the rational
q-expansion spanning property. This module gives the statements for Γ₁.
-/

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- The coefficientwise conjugation property at level `Γ₁(N)`, at infinity
(with parameter `exp(2πiτ)`) and after slashing (with parameter `exp(2πiτ/N)`).
We give the latter formula quantifying over the value `u` of the cyclotomic
character. -/
def QConjugates (σ : ℂ ≃+* ℂ) (N : ℕ) (k : ℤ) (f g : ℍ → ℂ) : Prop :=
  (∀ n, (qExpansion 1 g).coeff n = σ ((qExpansion 1 f).coeff n)) ∧
  ∀ u : (ZMod N)ˣ, (∀ z : ℂ, z ^ N = 1 → σ z = z ^ (u : ZMod N).val) →
    let D := Matrix.diagonal ![1, (u : ZMod N)]
    ∀ γ δ : SL(2, ℤ),
      (γ.val.map (Int.castRingHom (ZMod N))) * D = D * (δ.val.map (Int.castRingHom (ZMod N))) →
      ∀ n, (qExpansion N (g ∣[k] δ)).coeff n = σ ((qExpansion N (f ∣[k] γ)).coeff n)

/-- The hypothesis class giving Galois conjugates of `Γ₁(N)` modular and cusp forms and spanning by
rational forms. -/
class QGalois : Prop where
  modular {N : ℕ} [NeZero N] {k : ℤ} (σ : ℂ ≃+* ℂ) (f : ModularForm (Gamma1 N) k) :
    ∃ g : ModularForm (Gamma1 N) k, QConjugates σ N k f g
  cusp {N : ℕ} [NeZero N] {k : ℤ} (σ : ℂ ≃+* ℂ) (f : CuspForm (Gamma1 N) k) :
    ∃ g : CuspForm (Gamma1 N) k, QConjugates σ N k f g
  span (N : ℕ) [NeZero N] (k : ℤ) :
    Submodule.span ℂ {f : ModularForm (Gamma1 N) k |
      ∀ n, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 f).coeff n} = ⊤
  span_cusp (N : ℕ) [NeZero N] (k : ℤ) :
    Submodule.span ℂ {f : CuspForm (Gamma1 N) k |
      ∀ n, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 f).coeff n} = ⊤

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
