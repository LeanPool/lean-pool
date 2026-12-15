/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Cover families for selection principles

Covers are sets of subsets, so repeated enumerated members do not count as
new members. Nontrivial covers exclude the whole space. We also require a
cover family to be nonempty: this makes the usual selection properties
vacuous on the empty space. Omega covers cover each finite subset; gamma
covers are infinite with only finitely many members missing each point.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.SelectionPrinciples

universe u
variable {X : Type u}

/-- A nonempty nontrivial cover family of a set's entire ambient type. -/
structure IsCover (𝒰 : Set (Set X)) : Prop where
  /-- Empty families are excluded, including for the empty space. -/
  nonempty : 𝒰.Nonempty
  /-- Every point is covered. -/
  covers : ∀ x, ∃ U ∈ 𝒰, x ∈ U
  /-- The entire space is not a member. -/
  not_univ : univ ∉ 𝒰

/-- A cover is open if every member is open. -/
structure IsOpenCover [TopologicalSpace X] (𝒰 : Set (Set X)) : Prop extends IsCover 𝒰 where
  /-- All members of the cover are open sets. -/
  isOpen : ∀ U ∈ 𝒰, IsOpen U

/-- An omega cover contains a member covering each finite set. -/
structure IsOmegaCover (𝒰 : Set (Set X)) : Prop extends IsCover 𝒰 where
  /-- Every finite subset is contained in some member. -/
  finite_subset : ∀ F : Finset X, ∃ U ∈ 𝒰, (↑F : Set X) ⊆ U

/-- A gamma cover is infinite and each point misses only finitely many members. -/
structure IsGammaCover (𝒰 : Set (Set X)) : Prop extends IsCover 𝒰 where
  /-- Infinitely many distinct sets occur. -/
  infinite : 𝒰.Infinite
  /-- Each point belongs to all but finitely many members of the family. -/
  finite_missing : ∀ x, {U ∈ 𝒰 | x ∉ U}.Finite

/-- A cover family has no finite subcover. -/
def NoFiniteSubcover (𝒰 : Set (Set X)) : Prop :=
  ∀ F : Finset (Set X), (↑F : Set (Set X)) ⊆ 𝒰 → ⋃₀ (↑F : Set (Set X)) ≠ univ

/-- A gamma cover is an omega cover, using its distinct members. -/
theorem IsGammaCover.isOmegaCover {𝒰 : Set (Set X)} (h𝒰 : IsGammaCover 𝒰) :
    IsOmegaCover 𝒰 := by
  classical
  refine ⟨h𝒰.toIsCover, ?_⟩
  intro F
  let bad : Set (Set X) := ⋃ x ∈ F, {U ∈ 𝒰 | x ∉ U}
  have hb : bad.Finite := F.finite_toSet.biUnion (fun x _ ↦ h𝒰.finite_missing x)
  obtain ⟨U, hU, hnot⟩ := (h𝒰.infinite.sdiff hb).nonempty
  refine ⟨U, hU, ?_⟩
  intro x hx
  by_contra h
  exact hnot (mem_iUnion₂.mpr ⟨x, hx, hU, h⟩)

/-- Nontrivial omega covers must have infinitely many distinct members. -/
theorem IsOmegaCover.infinite {𝒰 : Set (Set X)} (h𝒰 : IsOmegaCover 𝒰) : 𝒰.Infinite := by
  classical
  intro hfin
  have hproper : ∀ U : 𝒰, ∃ x : X, x ∉ U.val := by
    intro U
    exact not_forall.mp (fun h ↦ h𝒰.not_univ ((eq_univ_iff_forall.mpr h) ▸ U.property))
  choose x hx using hproper
  let : Fintype 𝒰 := hfin.fintype
  obtain ⟨U, hU, hsub⟩ := h𝒰.finite_subset (Finset.univ.image x)
  exact hx ⟨U, hU⟩ (hsub (Finset.mem_image.mpr ⟨⟨U, hU⟩, Finset.mem_univ _, rfl⟩))

/-- Removing finitely many members of an omega cover preserves its finite-set condition. -/
theorem IsOmegaCover.finite_subset_avoid {𝒰 : Set (Set X)} (h𝒰 : IsOmegaCover 𝒰)
    (F : Finset X) {𝒱 : Set (Set X)} (h𝒱 : 𝒱.Finite) :
    ∃ U ∈ 𝒰 \ 𝒱, (↑F : Set X) ⊆ U := by
  classical
  let 𝒲 := 𝒰 ∩ 𝒱
  have hwfin : 𝒲.Finite := h𝒱.subset inter_subset_right
  have hproper : ∀ U : 𝒲, ∃ x : X, x ∉ U.val := by
    intro U
    exact not_forall.mp (fun h ↦ h𝒰.not_univ ((eq_univ_iff_forall.mpr h) ▸ U.property.1))
  choose x hx using hproper
  let : Fintype 𝒲 := hwfin.fintype
  obtain ⟨U, hU, hsub⟩ := h𝒰.finite_subset (F ∪ Finset.univ.image x)
  refine ⟨U, ⟨hU, ?_⟩, fun y hy ↦ hsub (Finset.mem_union_left _ hy)⟩
  intro hv
  exact hx ⟨U, hU, hv⟩ (hsub (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨⟨U, hU, hv⟩, Finset.mem_univ _, rfl⟩)))

/-- The class of nontrivial open covers. -/
def openCovers (X : Type u) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | IsOpenCover 𝒰}

/-- The class of open omega covers. -/
def omegaCovers (X : Type u) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | IsOpenCover 𝒰 ∧ IsOmegaCover 𝒰}

/-- The class of open gamma covers. -/
def gammaCovers (X : Type u) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | IsOpenCover 𝒰 ∧ IsGammaCover 𝒰}

/-- Every open gamma cover is an open omega cover. -/
theorem gammaCovers_subset_omegaCovers [TopologicalSpace X] :
    gammaCovers X ⊆ omegaCovers X := fun _ h ↦ ⟨h.1, h.2.isOmegaCover⟩

/-- Every open omega cover is an open cover. -/
theorem omegaCovers_subset_openCovers [TopologicalSpace X] :
    omegaCovers X ⊆ openCovers X := fun _ h ↦ h.1

end TopologyByExample.SelectionPrinciples
