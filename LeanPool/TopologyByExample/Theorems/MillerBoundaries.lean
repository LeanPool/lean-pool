/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerWideConnected

/-!
# Separating sets and Miller's boundary obstruction

A separating set has complement partitioned into two nonempty open sets.
Every dense connected set meets it. Failure of property B for a family of
such separators therefore makes a widely connected space biconnected.
Together with the puncture theorem this gives Miller's final implication,
independently of the substantial geometric and transfinite construction.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample.MillerTheory

variable {X : Type*} [TopologicalSpace X]

/-- A closed set whose complement has a nontrivial open separation. -/
def SeparatingSet (F : Set X) : Prop :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    U.Nonempty ∧ V.Nonempty ∧ U ∪ V = Fᶜ

/-- Separating sets are closed. -/
theorem SeparatingSet.isClosed {F : Set X} (hF : SeparatingSet F) : IsClosed F := by
  obtain ⟨U, V, hU, hV, _, _, _, hcov⟩ := hF
  rw [← isOpen_compl_iff, ← hcov]
  exact hU.union hV

/-- A dense connected set meets every separating set. -/
theorem SeparatingSet.inter_nonempty {F S : Set X} (hF : SeparatingSet F)
    (hS : IsPreconnected S) (hd : Dense S) : (F ∩ S).Nonempty := by
  obtain ⟨U, V, hU, hV, hdis, hUne, hVne, hcov⟩ := hF
  by_contra h
  have hsub : S ⊆ U ∪ V := by
    intro x hx
    rw [hcov]
    exact fun hxF ↦ h ⟨x, hxF, hx⟩
  obtain ⟨u, huS, huU⟩ := hd.exists_mem_open hU hUne
  obtain ⟨v, hvS, hvV⟩ := hd.exists_mem_open hV hVne
  obtain ⟨x, _, hxU, hxV⟩ := hS U V hU hV hsub ⟨u, huS, huU⟩ ⟨v, hvS, hvV⟩
  exact disjoint_left.mp hdis hxU hxV

/-- Restricting a separator to a dense subspace still separates that subspace. -/
theorem SeparatingSet.preimage_subtype {F M : Set X} (hF : SeparatingSet F) (hM : Dense M) :
    SeparatingSet ((Subtype.val : M → X) ⁻¹' F) := by
  obtain ⟨U, V, hU, hV, hdis, hUne, hVne, hcov⟩ := hF
  obtain ⟨u, huM, huU⟩ := hM.exists_mem_open hU hUne
  obtain ⟨v, hvM, hvV⟩ := hM.exists_mem_open hV hVne
  refine ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V, hU.preimage continuous_subtype_val,
    hV.preimage continuous_subtype_val, hdis.preimage Subtype.val,
    ⟨⟨u, huM⟩, huU⟩, ⟨⟨v, hvM⟩, hvV⟩, ?_⟩
  rw [← preimage_union, hcov, preimage_compl]

/-- Property B is a two-colouring meeting each member of the family in both colours. -/
def HasPropertyB (F : Set (Set X)) : Prop :=
  ∃ Q : Set X, ∀ B ∈ F, (B ∩ Q).Nonempty ∧ (B \ Q).Nonempty

omit [TopologicalSpace X] in
/-- Failure of property B means every transversal exhausts a member of the family. -/
theorem not_hasPropertyB_iff (F : Set (Set X)) : ¬HasPropertyB F ↔
    ∀ Q : Set X, (∀ B ∈ F, (B ∩ Q).Nonempty) → ∃ B ∈ F, B ⊆ Q := by
  classical
  constructor
  · intro h Q hQ
    by_contra hn
    push Not at hn
    apply h
    refine ⟨Q, fun B hB ↦ ⟨hQ B hB, ?_⟩⟩
    obtain ⟨x, hxB, hxQ⟩ := not_subset.mp (hn B hB)
    exact ⟨x, hxB, hxQ⟩
  · intro h ⟨Q, hQ⟩
    obtain ⟨B, hB, hBQ⟩ := h Q fun B hB ↦ (hQ B hB).1
    obtain ⟨x, hxB, hxQ⟩ := (hQ B hB).2
    exact hxQ (hBQ hxB)

/-- A non-two-colourable family of separators forces wide connectedness to be biconnected. -/
theorem biconnectedSpace_of_not_hasPropertyB [WidelyConnectedSpace X]
    (F : Set (Set X)) (hF : ∀ B ∈ F, SeparatingSet B) (hB : ¬HasPropertyB F) :
    BiconnectedSpace X where
  isPreconnected_univ := isPreconnected_univ
  partition_subsingleton S T hS hT hdis _ := by
    by_cases hSn : S.Subsingleton
    · exact Or.inl hSn
    by_cases hTn : T.Subsingleton
    · exact Or.inr hTn
    apply False.elim
    apply hB
    refine ⟨S, fun B hmem ↦ ⟨(hF B hmem).inter_nonempty hS
      (WidelyConnectedSpace.dense_of_preconnected S hS hSn), ?_⟩⟩
    obtain ⟨x, hxB, hxT⟩ := (hF B hmem).inter_nonempty hT
      (WidelyConnectedSpace.dense_of_preconnected T hT hTn)
    exact ⟨x, hxB, fun hxS ↦ disjoint_left.mp hdis hxS hxT⟩

/-- Miller's boundary obstruction gives biconnectedness without a dispersion point. -/
theorem biconnected_no_dispersion [T1Space X] [Nontrivial X] [WidelyConnectedSpace X]
    (F : Set (Set X)) (hF : ∀ B ∈ F, SeparatingSet B) (hB : ¬HasPropertyB F) :
    BiconnectedSpace X ∧ ¬HasDispersionPoint X :=
  ⟨biconnectedSpace_of_not_hasPropertyB F hF hB, WidelyConnectedSpace.not_hasDispersionPoint⟩

end TopologyByExample.MillerTheory
