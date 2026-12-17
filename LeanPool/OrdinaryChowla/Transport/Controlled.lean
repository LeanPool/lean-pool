/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Factor

/-! # Final factorization with bounds on the residual pair -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law

variable {G : Type*} [Group G] {L : Action G} {B : Subgroup G}
  {loc out residueBound : Bound G} {P T c m : ℕ}

/-- A bounded list of global factorizations controls every local one outside exceptional
primes. -/
def Controlled (L : Action G) (B : Subgroup G) (loc out residueBound : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g : G, ∃ E ⊆ primes P, T * E.card ≤ c * (primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ B) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a r : G, loc a r →
        rem (L p b g) (a, r) ∈ B → ∃ z ∈ S,
          a⁻¹ * L p b z.1 ∈ B ∧ r * (L p b z.2)⁻¹ ∈ B ∧
          residueBound (a⁻¹ * L p b z.1) (r * (L p b z.2)⁻¹)

theorem Factor.controlled (h : Factor L B ⊤ loc out P T c m)
    (hb : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r A R : G, loc a r → out A R →
      residueBound (a⁻¹ * L p b A) (r * (L p b R)⁻¹)) :
    Controlled L B loc out residueBound P T c m := by
  intro g
  obtain ⟨E, hE, he, S, hS, hs, hrow⟩ := h g (Subgroup.mem_top _)
  refine ⟨E, hE, he, S, hS, hs, ?_⟩
  intro p hp he b a r ha hr
  obtain ⟨z, hz, hl, hrr⟩ := hrow p hp he b a (Subgroup.mem_top _) r (Subgroup.mem_top _) ha hr
  exact ⟨z, hz, hl, hrr, hb p hp b a r _ _ ha (hs z hz).1⟩

end Chowla.Transport
