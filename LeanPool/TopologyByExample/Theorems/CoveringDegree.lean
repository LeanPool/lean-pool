/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.LocalCharacter
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Cardinal bounds for open subcovers

The Lindelöf degree is the least infinite cardinal bounding the size of an
open subcover. Relative covering bounds keep ambient open sets, which makes
closed-subspace inheritance available without changing carriers.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology Cardinal

namespace TopologyByExample.CardinalFunctions

universe u
variable {X : Type u} [TopologicalSpace X] {S : Set X} {κ μ : Cardinal.{u}}

/-- Every ambient open cover of a set has a subcover with at most `κ` members. -/
def HasCoverBound (S : Set X) (κ : Cardinal.{u}) : Prop :=
  ∀ B : Set (Set X), (∀ U ∈ B, IsOpen U) → S ⊆ ⋃₀ B →
    ∃ C ⊆ B, #C ≤ κ ∧ S ⊆ ⋃₀ C

/-- A larger cardinal is also a covering bound. -/
theorem HasCoverBound.mono (h : HasCoverBound S κ) (hκμ : κ ≤ μ) :
    HasCoverBound S μ := by
  intro B hB hSB
  obtain ⟨C, hCB, hC, hSC⟩ := h B hB hSB
  exact ⟨C, hCB, hC.trans hκμ, hSC⟩

/-- The set-family covering bound also selects a small subset of an indexing type. -/
theorem HasCoverBound.indexed {ι : Type u} (h : HasCoverBound S κ)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : S ⊆ ⋃ i, U i) :
    ∃ I : Set ι, #I ≤ κ ∧ S ⊆ ⋃ i ∈ I, U i := by
  classical
  obtain ⟨C, hCU, hC, hcovC⟩ := h (range U)
    (fun V ⟨i, hi⟩ => hi ▸ hU i) (by simpa only [sUnion_range] using hcov)
  choose f hf using fun V : C => hCU V.property
  refine ⟨range f, mk_range_le.trans hC, ?_⟩
  intro x hx
  obtain ⟨V, hVC, hxV⟩ := hcovC hx
  apply mem_iUnion₂.mpr
  refine ⟨f ⟨V, hVC⟩, mem_range_self _, ?_⟩
  simpa only [hf ⟨V, hVC⟩] using hxV

/-- A cover of a nonempty set has a subcover enumerated by a representative of its bound. -/
theorem HasCoverBound.enumerated {ι : Type u} (h : HasCoverBound S κ) (hS : S.Nonempty)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : S ⊆ ⋃ i, U i) :
    ∃ f : κ.out → ι, S ⊆ ⋃ i, U (f i) := by
  classical
  obtain ⟨I, hI, hcovI⟩ := h.indexed U hU hcov
  have : Nonempty I := by
    obtain ⟨x, hx⟩ := hS
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hcovI hx)
    exact ⟨⟨i, hi⟩⟩
  obtain ⟨e⟩ : Nonempty (I ↪ κ.out) := by
    apply (Cardinal.le_def I κ.out).mp
    simpa only [mk_out] using hI
  let g : κ.out → I := Function.invFun e
  have hg : Function.Surjective g := Function.invFun_surjective e.injective
  refine ⟨fun i => (g i).val, ?_⟩
  intro x hx
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hcovI hx)
  obtain ⟨i, hi⟩ := hg ⟨j, hj⟩
  exact mem_iUnion.mpr ⟨i, by simpa only [hi] using hxj⟩

/-- Every set has a covering bound given by the number of all ambient subsets. -/
theorem hasCoverBound_cardinal_sets (S : Set X) : HasCoverBound S #(Set X) := by
  intro B _ hSB
  exact ⟨B, Subset.rfl, mk_set_le B, hSB⟩

/-- A Lindelöf set has the countable covering bound. -/
theorem IsLindelof.hasCoverBound (hS : IsLindelof S) : HasCoverBound S ℵ₀ := by
  intro B hB hSB
  have hcov : S ⊆ ⋃ U ∈ B, U := by simpa only [sUnion_eq_biUnion] using hSB
  obtain ⟨C, hCB, hCc, hSC⟩ := hS.elim_countable_subcover_image hB hcov
  have : Countable C := hCc.to_subtype
  exact ⟨C, hCB, mk_le_aleph0, by simpa only [sUnion_eq_biUnion] using hSC⟩

/-- Closed sets inherit a covering bound from the whole space. -/
theorem HasCoverBound.closed_subset (h : HasCoverBound (univ : Set X) κ)
    (hS : IsClosed S) : HasCoverBound S κ := by
  classical
  intro B hB hSB
  have hopen : ∀ U ∈ insert Sᶜ B, IsOpen U := by
    intro U hU
    rcases mem_insert_iff.mp hU with rfl | hU
    · exact hS.isOpen_compl
    · exact hB U hU
  have hcov : (univ : Set X) ⊆ ⋃₀ insert Sᶜ B := by
    intro x _
    by_cases hx : x ∈ S
    · obtain ⟨U, hUB, hxU⟩ := hSB hx
      exact mem_sUnion.mpr ⟨U, mem_insert_of_mem _ hUB, hxU⟩
    · exact mem_sUnion.mpr ⟨Sᶜ, mem_insert _ _, hx⟩
  obtain ⟨C, hCB, hC, hcovC⟩ := h _ hopen hcov
  refine ⟨C ∩ B, inter_subset_right, ?_, ?_⟩
  · exact (mk_subtype_le_of_subset inter_subset_left).trans hC
  · intro x hx
    obtain ⟨U, hUC, hxU⟩ := hcovC (mem_univ x)
    have hUB : U ∈ B := by
      rcases mem_insert_iff.mp (hCB hUC) with rfl | hUB
      · exact False.elim (hxU hx)
      · exact hUB
    exact mem_sUnion.mpr ⟨U, ⟨hUC, hUB⟩, hxU⟩

/-- The least infinite bound on sizes of open subcovers. -/
noncomputable def lindelofDegree (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ | ℵ₀ ≤ κ ∧ HasCoverBound (univ : Set X) κ}

private theorem covering_cardinals_nonempty (X : Type u) [TopologicalSpace X] :
    {κ : Cardinal.{u} | ℵ₀ ≤ κ ∧ HasCoverBound (univ : Set X) κ}.Nonempty :=
  ⟨max ℵ₀ #(Set X), le_max_left _ _,
    (hasCoverBound_cardinal_sets univ).mono (le_max_right _ _)⟩

/-- Lindelöf degree uses the convention of being at least countably infinite. -/
theorem aleph0_le_lindelofDegree : ℵ₀ ≤ lindelofDegree X :=
  (csInf_mem (covering_cardinals_nonempty X)).1

/-- The minimum defining Lindelöf degree is itself a covering bound. -/
theorem hasCoverBound_lindelofDegree :
    HasCoverBound (univ : Set X) (lindelofDegree X) :=
  (csInf_mem (covering_cardinals_nonempty X)).2

/-- An infinite covering bound bounds Lindelöf degree. -/
theorem HasCoverBound.lindelofDegree_le (h : HasCoverBound (univ : Set X) κ)
    (hκ : ℵ₀ ≤ κ) : lindelofDegree X ≤ κ :=
  csInf_le' ⟨hκ, h⟩

/-- Above aleph-zero, the degree inequality is equivalent to the subcover property. -/
theorem lindelofDegree_le_iff (hκ : ℵ₀ ≤ κ) :
    lindelofDegree X ≤ κ ↔ HasCoverBound (univ : Set X) κ :=
  ⟨fun h => hasCoverBound_lindelofDegree.mono h,
    fun h => h.lindelofDegree_le hκ⟩

/-- Every Lindelöf space, including a finite or empty one, has degree aleph-zero. -/
theorem lindelofDegree_eq_aleph0 [LindelofSpace X] : lindelofDegree X = ℵ₀ :=
  le_antisymm ((IsLindelof.hasCoverBound
    (isLindelof_univ : IsLindelof (univ : Set X))).lindelofDegree_le le_rfl)
    aleph0_le_lindelofDegree

/-- A closed set has the covering bound of the whole space. -/
theorem IsClosed.hasCoverBound_lindelofDegree (hS : IsClosed S) :
    HasCoverBound S (lindelofDegree X) :=
  (CardinalFunctions.hasCoverBound_lindelofDegree (X := X)).closed_subset hS

end TopologyByExample.CardinalFunctions
