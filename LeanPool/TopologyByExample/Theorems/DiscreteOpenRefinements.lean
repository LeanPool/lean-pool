/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CollectionwiseNormal

/-!
# Discrete open expansions inside prescribed neighbourhoods

Collectionwise normality first gives disjoint expansions. Normality then shrinks
a neighbourhood of their closed union, making the open expansions a discrete
family in the entire ambient space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Discrete closed families have discrete open expansions subordinate to any
prescribed open neighbourhoods of their members. -/
theorem CollectionwiseNormalSpace.discrete_open_expansion [CollectionwiseNormalSpace X]
    {ι : Type*} (H O : ι → Set X) (hHc : ∀ i, IsClosed (H i))
    (hH : IsDiscreteFamily H) (hOo : ∀ i, IsOpen (O i)) (hHO : ∀ i, H i ⊆ O i) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, H i ⊆ W i) ∧
      (∀ i, W i ⊆ O i) ∧ IsDiscreteFamily W := by
  obtain ⟨U, hUo, hHU, hUU⟩ := CollectionwiseNormalSpace.disjoint_open_expansion H hHc hH
  let V (i : ι) := U i ∩ O i
  have hVo i : IsOpen (V i) := (hUo i).inter (hOo i)
  have hHV i : H i ⊆ V i := fun _ hx ↦ ⟨hHU i hx, hHO i hx⟩
  have hVV : Pairwise (fun i j ↦ Disjoint (V i) (V j)) :=
    fun _ _ hij ↦ (hUU hij).mono inter_subset_left inter_subset_left
  have hclosed : IsClosed (⋃ i, H i) := by
    simpa using hH.isClosed_biUnion hHc univ
  obtain ⟨A, hAo, hHA, hAV⟩ := normal_exists_closure_subset hclosed
    (isOpen_iUnion hVo) (iUnion_mono hHV)
  let W (i : ι) := V i ∩ A
  refine ⟨W, fun i ↦ (hVo i).inter hAo, ?_, ?_, ?_⟩
  · intro i x hx
    exact ⟨hHV i hx, hHA (mem_iUnion.2 ⟨i, hx⟩)⟩
  · exact fun _ _ hx ↦ hx.1.2
  · intro x
    by_cases hx : x ∈ closure A
    · obtain ⟨i, hxi⟩ := mem_iUnion.1 (hAV hx)
      refine ⟨V i, hVo i, hxi, ?_⟩
      intro j k hj hk
      have he : ∀ j, (V i ∩ W j).Nonempty → j = i := by
        rintro j ⟨y, hyi, hyj⟩
        by_contra hji
        exact disjoint_left.1 (hVV hji) hyj.1 hyi
      exact (he j hj).trans (he k hk).symm
    · refine ⟨(closure A)ᶜ, isClosed_closure.isOpen_compl, hx, ?_⟩
      rintro i j ⟨y, hyA, hyi⟩ _
      exact False.elim (hyA (subset_closure hyi.2))

end TopologyByExample
