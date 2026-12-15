/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.LocallyFinite

/-!
# Discrete families of subsets

A family is discrete if every point has an open neighbourhood meeting at most
one member. For closed members this is equivalent to pairwise disjointness and
closedness of the union of every subfamily. This is the family formulation used
in Rudin's collectionwise-normality proof and in Bing's examples.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- Every point has an open neighbourhood meeting at most one member of the family. -/
def IsDiscreteFamily (F : ι → Set X) : Prop :=
  ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧
    ∀ i j, (U ∩ F i).Nonempty → (U ∩ F j).Nonempty → i = j

/-- Distinct members of a discrete family are disjoint. -/
theorem IsDiscreteFamily.pairwiseDisjoint {F : ι → Set X} (hF : IsDiscreteFamily F) :
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by
  intro i j hij
  rw [disjoint_left]
  intro x hxi hxj
  obtain ⟨U, -, hxU, hU⟩ := hF x
  exact hij (hU i j ⟨x, hxU, hxi⟩ ⟨x, hxU, hxj⟩)

/-- A discrete family is locally finite. -/
theorem IsDiscreteFamily.locallyFinite {F : ι → Set X} (hF : IsDiscreteFamily F) :
    LocallyFinite F := by
  intro x
  obtain ⟨U, hUo, hxU, hU⟩ := hF x
  refine ⟨U, hUo.mem_nhds hxU, Set.Subsingleton.finite ?_⟩
  intro i hi j hj
  change (F i ∩ U).Nonempty at hi
  change (F j ∩ U).Nonempty at hj
  exact hU i j (by simpa only [inter_comm] using hi) (by simpa only [inter_comm] using hj)

/-- Every subfamily of a discrete family is discrete. -/
theorem IsDiscreteFamily.comp_injective {F : ι → Set X} (hF : IsDiscreteFamily F)
    {κ : Type*} {g : κ → ι} (hg : Function.Injective g) : IsDiscreteFamily (F ∘ g) := by
  intro x
  obtain ⟨U, hUo, hxU, hU⟩ := hF x
  exact ⟨U, hUo, hxU, fun i j hi hj ↦ hg (hU (g i) (g j) hi hj)⟩

/-- A union of any subfamily of a discrete closed family is closed. -/
theorem IsDiscreteFamily.isClosed_biUnion {F : ι → Set X} (hF : IsDiscreteFamily F)
    (hFc : ∀ i, IsClosed (F i)) (J : Set ι) : IsClosed (⋃ i ∈ J, F i) := by
  have hlf := (hF.comp_injective (g := fun i : J ↦ i.val) Subtype.val_injective).locallyFinite
  simpa only [iUnion_subtype, Function.comp_def] using hlf.isClosed_iUnion (fun i ↦ hFc i.val)

/-- Pairwise disjoint sets whose every subfamily has closed union form a discrete family. -/
theorem isDiscreteFamily_of_pairwiseDisjoint_of_isClosed_biUnion {F : ι → Set X}
    (hpair : Pairwise (fun i j ↦ Disjoint (F i) (F j)))
    (hclosed : ∀ J : Set ι, IsClosed (⋃ i ∈ J, F i)) :
    IsDiscreteFamily F := by
  classical
  intro x
  by_cases hx : ∃ i, x ∈ F i
  · obtain ⟨i, hxi⟩ := hx
    let U := (⋃ j ∈ ({i}ᶜ : Set ι), F j)ᶜ
    have hxU : x ∈ U := by
      intro hxU
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.1 hxU
      exact disjoint_left.1 (hpair (fun h ↦ hji h.symm)) hxi hxj
    refine ⟨U, (hclosed _).isOpen_compl, hxU, ?_⟩
    intro j k hj hk
    have he : ∀ j, (U ∩ F j).Nonempty → j = i := by
      rintro j ⟨y, hyU, hyj⟩
      by_contra hji
      exact hyU (mem_iUnion₂.2 ⟨j, hji, hyj⟩)
    exact (he j hj).trans (he k hk).symm
  · refine ⟨(⋃ i, F i)ᶜ, ?_, ?_, ?_⟩
    · simpa using (hclosed univ).isOpen_compl
    · intro h
      exact hx (mem_iUnion.1 h)
    · rintro i j ⟨y, hyU, hyi⟩ _
      exact False.elim (hyU (mem_iUnion.2 ⟨i, hyi⟩))

end TopologyByExample
