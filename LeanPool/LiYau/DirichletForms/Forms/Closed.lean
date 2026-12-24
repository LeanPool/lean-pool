/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Forms.Energy

/-!
# Closed and closable forms

Sequential definitions in terms of squared energy avoid replacing the inherited
norm on a submodule. Their equivalence with the usual Hilbert-space formulations
is a future theorem, not an additional axiom.
-/

@[expose] public section

namespace DirichletForms.SymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The form domain is dense in the ambient space. -/
def HasDenseDomain (E : SymmetricForm H) : Prop :=
  Dense (E.domain : Set H)

/-- Cauchy in the norm squared E(u,u) + ‖u‖². -/
def IsEnergyCauchy (E : SymmetricForm H) (u : ℕ → E.domain) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
    E.energyOne (u n - u m) < ε

/-- Convergence in the energy norm. -/
def IsEnergyLimit (E : SymmetricForm H) (u : ℕ → E.domain) (v : E.domain) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    E.energyOne (u n - v) < ε

/-- A form is closed when its energy space is complete. -/
def IsClosed (E : SymmetricForm H) : Prop :=
  ∀ u : ℕ → E.domain, E.IsEnergyCauchy u → ∃ v : E.domain, E.IsEnergyLimit u v

/-- Sequential closability criterion for nonnegative forms. -/
def IsClosable (E : SymmetricForm H) : Prop :=
  ∀ u : ℕ → E.domain,
    E.IsEnergyCauchy u →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖(u n : H)‖ < ε) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → E.energy (u n) < ε)

end DirichletForms.SymmetricForm
