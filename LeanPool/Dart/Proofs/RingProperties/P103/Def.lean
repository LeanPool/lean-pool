/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000103 -/

@[expose] public section

universe u

namespace DartLean

/-- `PROP_000103`, "finitely cogenerated": DART states it as "the ring is finitely
cogenerated as a right module", i.e. whenever a family of submodules of `R` has zero
intersection, some finite subfamily already has zero intersection.

Per this project's left-handed convention we use `Ideal R = Submodule R R`,
the *left* ideal lattice, rather than flipping to `Rᵐᵒᵖ`. DART records
`symmetric = false`, so this is a plain `RingProperty`.

The index type is restricted to `Type u`, the universe of `R` itself. This is no loss
of generality: only the *image* of the family in `Ideal R : Type u` matters, so a
family indexed by any type can be reindexed by a subset of `Ideal R`. -/
@[dart_property]
def P103 : RingProperty.{u} where
  toPred R := ∀ (ι : Type u) (N : ι → Ideal R), (⨅ i, N i) = ⊥ →
    ∃ s : Finset ι, (⨅ i ∈ s, N i) = ⊥
  well_defined {R S} _ _ φ h := by
    intro ι N hN
    set e := φ.idealComapOrderIso with he
    have hMN : (⨅ i, e (N i)) = ⊥ := by
      rw [← e.map_iInf, hN, e.map_bot]
    obtain ⟨s, hs⟩ := h ι (fun i => e (N i)) hMN
    refine ⟨s, e.injective ?_⟩
    rw [e.map_iInf₂, hs, e.map_bot]

section

universe v w

open scoped Classical in
/-- `P103` quantifies its index type `ι` over the ring's own universe, so (unlike most other
properties) the two directions of `ulift_iff` genuinely differ: the docstring on
`P103` itself already explains why this is harmless — only the *image* of the family in
`Ideal R` matters, so a family indexed by any (possibly larger) type can be reindexed by a subset
of `Ideal R`, which lives back in `R`'s own universe. This lemma carries out that reindexing for
the "shrink a big-universe-indexed family to a small-universe one" direction. -/
theorem P103_shrink {L : Type v} [CompleteLattice L] {ι' : Type*} (M : ι' → L)
    (hM : (⨅ i, M i) = ⊥)
    (hsmall : ∀ (ι : Type v) (N : ι → L), (⨅ i, N i) = ⊥ →
      ∃ s : Finset ι, (⨅ i ∈ s, N i) = ⊥) :
    ∃ s' : Finset ι', (⨅ i ∈ s', M i) = ⊥ := by
  have hMrange : (⨅ x : ↥(Set.range M), (x : L)) = ⊥ := by
    have heq : (⨅ x : ↥(Set.range M), (x : L)) = ⨅ i, M i := by
      apply le_antisymm
      · exact le_iInf fun i =>
          iInf_le (fun x : ↥(Set.range M) => (x : L)) ⟨M i, Set.mem_range_self i⟩
      · exact le_iInf fun x => x.property.choose_spec ▸ iInf_le M x.property.choose
    rw [heq, hM]
  obtain ⟨s, hs⟩ := hsmall (↥(Set.range M)) (fun x => (x : L)) hMrange
  -- For each `x` in the (finite) image, choose a preimage under `M`.
  choose f hf using fun x : ↥(Set.range M) => x.property
  refine ⟨s.image f, ?_⟩
  apply le_antisymm _ bot_le
  calc (⨅ i ∈ s.image f, M i) ≤ ⨅ x ∈ s, M (f x) := by
        exact le_iInf₂ fun x hx => iInf₂_le (f x) (Finset.mem_image_of_mem f hx)
    _ = ⨅ x ∈ s, (x : L) := by simp only [hf]
    _ = ⊥ := hs

/-- `P103` ("finitely cogenerated") is invariant under `ULift`. -/
theorem P103.ulift_iff : RingPropertyULifts.{v, w} P103 P103 := fun {R : Type v} [Ring R] => by
  set e : Ideal R ≃o Ideal (ULift.{w} R) := ULift.ringEquiv.idealComapOrderIso with he
  constructor
  · intro hbig
    change ∀ (ι : Type v) (N : ι → Ideal R), (⨅ i, N i) = ⊥ → ∃ s : Finset ι, (⨅ i ∈ s, N i) = ⊥
    intro ι N hN
    have hN' : (⨅ i' : ULift.{w} ι, e (N (Equiv.ulift i'))) = ⊥ := by
      rw [Equiv.iInf_comp (Equiv.ulift (α := ι)) (g := fun i => e (N i)), ← e.map_iInf, hN,
        e.map_bot]
    obtain ⟨s', hs'⟩ := hbig (ULift.{w} ι) (fun i' => e (N (Equiv.ulift i'))) hN'
    refine ⟨s'.map (Equiv.ulift (α := ι)).toEmbedding, e.injective ?_⟩
    rw [e.map_iInf₂, e.map_bot]
    rw [← Finset.inf_eq_iInf] at hs' ⊢
    rw [Finset.inf_map]
    exact hs'
  · intro hsmall
    change ∀ (ι' : Type (max v w)) (N' : ι' → Ideal (ULift.{w} R)),
      (⨅ i, N' i) = ⊥ → ∃ s' : Finset ι', (⨅ i ∈ s', N' i) = ⊥
    have hsmall' : ∀ (ι : Type v) (N : ι → Ideal R), (⨅ i, N i) = ⊥ →
        ∃ s : Finset ι, (⨅ i ∈ s, N i) = ⊥ := hsmall
    intro ι' N' hN'
    have hM : (⨅ i', e.symm (N' i')) = ⊥ := by
      rw [← e.symm.map_iInf, hN', e.symm.map_bot]
    obtain ⟨s', hs'⟩ := P103_shrink (fun i' => e.symm (N' i')) hM hsmall'
    refine ⟨s', e.symm.injective ?_⟩
    rw [e.symm.map_iInf₂, e.symm.map_bot]
    exact hs'

end

end DartLean
