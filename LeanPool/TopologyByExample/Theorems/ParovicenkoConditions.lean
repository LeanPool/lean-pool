/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountableClopenExtension
public import Mathlib.Topology.Perfect
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The topological conditions in Parovičenko's characterization

On compact Hausdorff spaces the F-space condition is equivalently separation
of the closures of disjoint open F-sigma sets. We use that exact formulation,
and prove its equivalence with countable clopen separation in the
zero-dimensional case.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace Cardinal
namespace TopologyByExample.ClopenPatterns

variable {X : Type*} [TopologicalSpace X]

/-- The open-F-sigma formulation of the F-space condition, used on compact spaces. -/
def DisjointOpenFsigmaClosures (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → IsGδ Uᶜ → IsGδ Vᶜ →
    Disjoint U V → Disjoint (closure U) (closure V)

/-- Every nonempty G-delta has nonempty interior. -/
def NonemptyGdeltaInterior (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, IsGδ s → s.Nonempty → (interior s).Nonempty

/-- A compact set in an open set is contained in an intervening clopen set. -/
theorem exists_clopen_between [ZeroDimensionalSpace X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ C : Clopens X, K ⊆ C ∧ (C : Set X) ⊆ U := by
  choose V hV hxV hVU using fun x : K ↦ exists_isClopen_mem_of_isOpen hU (hKU x.property)
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover V (fun x ↦ (hV x).isOpen)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  refine ⟨⟨⋃ x ∈ F, V x, isClopen_biUnion_finset fun x _ ↦ hV x⟩, hF, ?_⟩
  exact iUnion₂_subset fun x _ ↦ hVU x

/-- Disjoint open F-sigma closures imply countable clopen separation. -/
theorem DisjointOpenFsigmaClosures.countableSeparation [CompactSpace X]
    [ZeroDimensionalSpace X] (h : DisjointOpenFsigmaClosures X) : CountableSeparation X := by
  intro A B hd
  have hg (A : ℕ → Clopens X) : IsGδ (⋃ n, (A n : Set X))ᶜ := by
    rw [compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun n ↦ (A n).isClopen.compl.isOpen
  have hc := h _ _ (isOpen_iUnion fun n ↦ (A n).isOpen)
    (isOpen_iUnion fun n ↦ (B n).isOpen) (hg A) (hg B) hd
  obtain ⟨C, hAC, hCB⟩ := exists_clopen_between isClosed_closure.isCompact
    isClosed_closure.isOpen_compl hc.subset_compl_right
  refine ⟨C, subset_closure.trans hAC, ?_⟩
  intro x hx hxc
  exact hCB hxc (subset_closure hx)

/-- In a compact zero-dimensional space every open F-sigma is a countable union of clopens. -/
theorem exists_clopen_union [CompactSpace X] [ZeroDimensionalSpace X]
    {U : Set X} (hU : IsOpen U) (hg : IsGδ Uᶜ) :
    ∃ A : ℕ → Clopens X, U = ⋃ n, (A n : Set X) := by
  obtain ⟨V, hV, he⟩ := isGδ_iff_eq_iInter_nat.mp hg
  have hu : U = ⋃ n, (V n)ᶜ := by
    have hh := congrArg compl he
    simpa only [compl_compl, compl_iInter] using hh
  have hsub (n) : (V n)ᶜ ⊆ U := hu ▸ subset_iUnion (fun k ↦ (V k)ᶜ) n
  choose A hVA hAU using fun n ↦
    exists_clopen_between (hV n).isClosed_compl.isCompact hU (hsub n)
  refine ⟨A, Subset.antisymm ?_ (iUnion_subset hAU)⟩
  rw [hu]
  exact iUnion_mono hVA

/-- Countable clopen separation implies the open-F-sigma closure condition. -/
theorem CountableSeparation.disjointOpenFsigmaClosures [CompactSpace X]
    [ZeroDimensionalSpace X] (h : CountableSeparation X) : DisjointOpenFsigmaClosures X := by
  intro U V hU hV hgU hgV hd
  obtain ⟨A, rfl⟩ := exists_clopen_union hU hgU
  obtain ⟨B, rfl⟩ := exists_clopen_union hV hgV
  obtain ⟨C, hAC, hBC⟩ := h A B hd
  exact disjoint_compl_right.mono
    (closure_minimal hAC C.isClosed) (closure_minimal hBC C.isClopen.compl.isClosed)

/-- The two F-space formulations agree for compact zero-dimensional spaces. -/
theorem disjointOpenFsigmaClosures_iff_countableSeparation [CompactSpace X]
    [ZeroDimensionalSpace X] : DisjointOpenFsigmaClosures X ↔ CountableSeparation X :=
  ⟨DisjointOpenFsigmaClosures.countableSeparation, CountableSeparation.disjointOpenFsigmaClosures⟩

/-- In a space without isolated points, nonempty G-delta interior is automatically infinite. -/
theorem NonemptyGdeltaInterior.infinite [T1Space X] [PerfectSpace X]
    (h : NonemptyGdeltaInterior X) : InfiniteGdeltaInterior X := by
  intro s hs hn
  obtain ⟨x, hx⟩ := h s hs hn
  exact infinite_of_mem_nhds x (isOpen_interior.mem_nhds hx)

/-- Infinite G-delta interior includes the nonempty-interior condition. -/
theorem InfiniteGdeltaInterior.nonempty (h : InfiniteGdeltaInterior X) :
    NonemptyGdeltaInterior X := fun s hs hn ↦ (h s hs hn).nonempty

/-- A topological space has a base of cardinality at most the given cardinal. -/
def WeightAtMost (X : Type*) [TopologicalSpace X] (κ : Cardinal) : Prop :=
  ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B ≤ κ

/-- Exact weight, stated without making a choice of a particular smallest base. -/
def HasWeight (X : Type*) [TopologicalSpace X] (κ : Cardinal) : Prop :=
  WeightAtMost X κ ∧ ∀ B : Set (Set X), IsTopologicalBasis B → κ ≤ #B

/-- In a compact space, a clopen set is a finite union from any base. -/
theorem exists_finite_basis_union [CompactSpace X] {B : Set (Set X)}
    (hB : IsTopologicalBasis B) (U : Clopens X) :
    ∃ F : Finset B, (U : Set X) = ⋃ b ∈ F, (b : Set X) := by
  classical
  choose V hV hxV hVU using fun x : U ↦ hB.mem_nhds_iff.mp (U.isOpen.mem_nhds x.property)
  obtain ⟨F, hF⟩ := U.isClosed.isCompact.elim_finite_subcover V
    (fun x ↦ hB.isOpen (hV x)) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let f : U → B := fun x ↦ ⟨V x, hV x⟩
  refine ⟨F.image f, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion₂.mpr ⟨f u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, hxu⟩
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
    exact hVU u hxb

/-- A bound on the weight bounds the number of clopens by finite subsets of a base. -/
theorem cardinal_clopens_le [CompactSpace X] {κ : Cardinal}
    (hκ : ℵ₀ ≤ κ) (hw : WeightAtMost X κ) : #(Clopens X) ≤ κ := by
  classical
  obtain ⟨B, hB, hBc⟩ := hw
  choose F hF using exists_finite_basis_union hB
  have hi : Function.Injective F := by
    intro U V he
    apply Clopens.ext
    rw [hF U, hF V, he]
  calc
    #(Clopens X) ≤ #(Finset B) := mk_le_of_injective hi
    _ ≤ #(List B) := mk_le_of_surjective List.toFinset_surjective
    _ ≤ max ℵ₀ #B := mk_list_le_max _
    _ ≤ κ := max_le hκ hBc

end TopologyByExample.ClopenPatterns
