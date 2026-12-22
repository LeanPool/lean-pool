/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import Mathlib.Order.Irreducible

/-!
# Lattices whose irreducibles are prime

In a well-founded join-semilattice with a bottom element, every element is a finite join of
sup-irreducibles below it (`exists_supIrred_decomposition`). This makes
`a ↦ {x | SupIrred x ∧ x ≤ a}` an order embedding into sets, including in the finite case.
The map turns joins into unions exactly when every sup-irreducible element is sup-prime.
In a well-founded lattice with a bottom element this condition is equivalent to distributivity.
Mathlib's `supPrime_iff_supIrred` gives the forward implication from distributivity. The converse
uses the embedding.

The diamond `M₃` shows that the hypothesis is needed: its atoms are sup-irreducible, the set of
irreducibles below `a ⊔ b` is `{a, b, c}`, and `{a} ∪ {b}` is smaller.

This file adapts the [prime strata formalization][prime-strata] by using `supIrredBelow` for the
strata and extracting the lattice results without the formalized diamond or archive registration.

[prime-strata]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/7e4b2d897e24c38e13004bdc0416999147b7d779/Literature/Order/Alderliefste2612_02941PrimeStrata.lean

## Main statements

* `le_iff_supIrredBelow_subset`: `a ≤ b ↔ supIrredBelow a ⊆ supIrredBelow b`.
* `supIrredBelow_sup_iff`: joins go to unions iff every sup-irreducible is sup-prime.
* `forall_supPrime_iff_inf_sup_le`: every sup-irreducible is sup-prime iff the lattice is
  distributive.
-/

public section

variable {α : Type*}

section SemilatticeSup

variable [SemilatticeSup α]

/-- The sup-irreducible elements below `a`. -/
def supIrredBelow (a : α) : Set α := {x | SupIrred x ∧ x ≤ a}

theorem mem_supIrredBelow {a x : α} : x ∈ supIrredBelow a ↔ SupIrred x ∧ x ≤ a := Iff.rfl

theorem union_subset_supIrredBelow_sup (a b : α) :
    supIrredBelow a ∪ supIrredBelow b ⊆ supIrredBelow (a ⊔ b) := by
  rintro x (⟨hx, h⟩ | ⟨hx, h⟩)
  · exact ⟨hx, h.trans le_sup_left⟩
  · exact ⟨hx, h.trans le_sup_right⟩

/-- `x ↦ {irreducibles below x}` turns joins into unions iff every irreducible is sup-prime. -/
theorem supIrredBelow_sup_iff :
    (∀ a b : α, supIrredBelow (a ⊔ b) = supIrredBelow a ∪ supIrredBelow b) ↔
      ∀ x : α, SupIrred x → SupPrime x := by
  constructor
  · intro h x hx
    refine ⟨hx.1, fun {b c} hle => ?_⟩
    have : x ∈ supIrredBelow (b ⊔ c) := ⟨hx, hle⟩
    rw [h] at this
    rcases this with h' | h'
    · exact Or.inl h'.2
    · exact Or.inr h'.2
  · intro h a b
    refine Set.Subset.antisymm ?_ (union_subset_supIrredBelow_sup a b)
    rintro x ⟨hx, hle⟩
    rcases ((h x hx).le_sup).1 hle with h' | h'
    · exact Or.inl ⟨hx, h'⟩
    · exact Or.inr ⟨hx, h'⟩

variable [OrderBot α] [WellFoundedLT α]

/-- In a well-founded join-semilattice with bottom, order is reflected by the sets of
sup-irreducibles below each element. -/
theorem le_iff_supIrredBelow_subset {a b : α} : a ≤ b ↔ supIrredBelow a ⊆ supIrredBelow b := by
  refine ⟨fun h x hx => ⟨hx.1, hx.2.trans h⟩, fun h => ?_⟩
  obtain ⟨s, rfl, hs⟩ := exists_supIrred_decomposition a
  exact Finset.sup_le fun x hx => (h ⟨hs hx, Finset.le_sup (f := id) hx⟩).2

end SemilatticeSup

section Lattice

variable [Lattice α]

theorem supIrredBelow_inf (a b : α) :
    supIrredBelow (a ⊓ b) = supIrredBelow a ∩ supIrredBelow b := by
  ext x
  simp only [mem_supIrredBelow, Set.mem_inter_iff, le_inf_iff]
  tauto

variable [OrderBot α] [WellFoundedLT α]

/-- A well-founded lattice with bottom is distributive iff every sup-irreducible element is
sup-prime. -/
theorem forall_supPrime_iff_inf_sup_le :
    (∀ x : α, SupIrred x → SupPrime x) ↔ ∀ x y z : α, x ⊓ (y ⊔ z) ≤ x ⊓ y ⊔ x ⊓ z := by
  constructor
  · intro h x y z
    have hs := supIrredBelow_sup_iff.2 h
    rw [le_iff_supIrredBelow_subset, hs, supIrredBelow_inf, supIrredBelow_inf, supIrredBelow_inf,
      hs]
    rintro w ⟨hwx, hwy | hwz⟩
    · exact Or.inl ⟨hwx, hwy⟩
    · exact Or.inr ⟨hwx, hwz⟩
  · intro h x hx
    let _ : DistribLattice α := DistribLattice.ofInfSupLe h
    exact supPrime_iff_supIrred.2 hx

end Lattice
