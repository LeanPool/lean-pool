/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalTwoCopyDeletion

/-! # Thermal Restricted Swap -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Γ : Type*} [DecidableEq Γ] [Fintype Γ]

/-- Hard-core gas restricted to one common finite alphabet of allowed objects. -/
def restrictedAllowed (C : Γ → Γ → Prop) (inside : Γ → Prop) (U : Finset Γ) : Prop :=
  pairAllowed C U ∧ ∀ γ ∈ U, inside γ

omit [Fintype Γ] [DecidableEq Γ] in
theorem restrictedAllowed_empty (C : Γ → Γ → Prop) (inside : Γ → Prop) :
    restrictedAllowed C inside ∅ :=
  ⟨pairAllowed_empty C, by simp⟩

omit [DecidableEq Γ] [Fintype Γ] in
theorem restrictedAllowed_hereditary (C : Γ → Γ → Prop) (inside : Γ → Prop) (U V : Finset Γ)
    (h : V ⊆ U) (hU : restrictedAllowed C inside U) : restrictedAllowed C inside V :=
  ⟨pairAllowed_hereditary C U V h hU.1, fun γ hγ => hU.2 γ (h hγ)⟩

/-- All rooted clusters can be exchanged when none contains an excluded species. -/
def restrictedSwapGood (C : Γ → Γ → Prop) (inside root : Γ → Prop) (p : Finset Γ × Finset Γ) :
    Prop :=
  (pairAllowed C p.1 ∧ restrictedAllowed C inside p.2) ∧
    ∀ γ ∈ p.1 ∪ p.2, clusterSpecies C root (p.1 ∪ p.2) γ → inside γ

/-- Exchange all rooted components on the successful coupling event; leave
both copies unchanged on the failure event to make the map an involution. -/
def restrictedSwap (C : Γ → Γ → Prop) (inside root : Γ → Prop) (p : Finset Γ × Finset Γ) :
    Finset Γ × Finset Γ :=
  if restrictedSwapGood C inside root p then swapSpecies (clusterSpecies C root (p.1 ∪ p.2)) p
  else p

omit [Fintype Γ] in
theorem restrictedSwapGood_conserved (C : Γ → Γ → Prop) (hC : ∀ ⦃a b⦄, C a b → C b a)
    (inside root : Γ → Prop) (p : Finset Γ × Finset Γ)
    (h : restrictedSwapGood C inside root p) :
    restrictedSwapGood C inside root (swapSpecies (clusterSpecies C root (p.1 ∪ p.2)) p) :=
  by
  let K := clusterSpecies C root (p.1 ∪ p.2)
  let q := swapSpecies K p
  have hAllow :=
    swapSpecies_allowed C K p hC (clusterSpecies_separated C root _) h.1.1 h.1.2.1
  constructor
  · refine ⟨hAllow.1, hAllow.2, ?_⟩
    intro x hx
    change x ∈ q.2 at hx
    rw [mem_swapSpecies_right] at hx
    by_cases hK : K x
    · rw [ite_eq_left hK] at hx
      exact h.2 x (mem_union_left _ hx) hK
    · rw [ite_eq_right hK] at hx
      exact h.1.2.2 x hx
  · change ∀ γ ∈ q.1 ∪ q.2, clusterSpecies C root (q.1 ∪ q.2) γ → inside γ
    rw [swapSpecies_union]
    exact h.2

omit [Fintype Γ] in
theorem restrictedSwap_involutive (C : Γ → Γ → Prop) (hC : ∀ ⦃a b⦄, C a b → C b a)
    (inside root : Γ → Prop) : Function.Involutive (restrictedSwap C inside root) :=
  by
  intro p
  by_cases h : restrictedSwapGood C inside root p
  · have he :
      restrictedSwap C inside root p = swapSpecies (clusterSpecies C root (p.1 ∪ p.2)) p :=
      ite_eq_left h
    rw [he]
    unfold restrictedSwap
    rw [ite_eq_left (restrictedSwapGood_conserved C hC inside root p h), swapSpecies_union]
    exact swapSpecies_involutive _ _
  · simp [restrictedSwap, h]

omit [Fintype Γ] in
theorem restrictedSwap_good_iff (C : Γ → Γ → Prop) (hC : ∀ ⦃a b⦄, C a b → C b a)
    (inside root : Γ → Prop) (p : Finset Γ × Finset Γ) :
    restrictedSwapGood C inside root (restrictedSwap C inside root p) ↔
      restrictedSwapGood C inside root p :=
  by
  by_cases h : restrictedSwapGood C inside root p
  · simpa only [restrictedSwap, h, ite_true, iff_true] using
      restrictedSwapGood_conserved C hC inside root p h
  · simp [restrictedSwap, h]


/-- Product law of one full and one restricted independent copy. -/
def mixedGasMass (left right : Finset Γ → ℝ) (p : Finset Γ × Finset Γ) : ℝ :=
  left p.1 * right p.2

theorem restrictedSwap_gas_invariant (C : Γ → Γ → Prop) (hC : ∀ ⦃a b⦄, C a b → C b a)
    (inside root : Γ → Prop) (act : Γ → ℝ) (p : Finset Γ × Finset Γ) :
    mixedGasMass (gasMass (pairAllowed C) act) (gasMass (restrictedAllowed C inside) act)
        (restrictedSwap C inside root p) =
      mixedGasMass (gasMass (pairAllowed C) act) (gasMass (restrictedAllowed C inside) act)
        p :=
  by
  by_cases h : restrictedSwapGood C inside root p
  · have h' := restrictedSwapGood_conserved C hC inside root p h
    have he :
      restrictedSwap C inside root p = swapSpecies (clusterSpecies C root (p.1 ∪ p.2)) p :=
      ite_eq_left h
    rw [he]
    simp only [mixedGasMass, gasMass, gasWeight, h.1.1, h.1.2, h'.1.1, h'.1.2, ite_true]
    rw [div_mul_div_comm, div_mul_div_comm, swapSpecies_prod]
  · simp [restrictedSwap, h]

end
end U1.OpenFace
