/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.IndecomposableContinua
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Composants of indecomposable metric continua

A composant consists of points sharing a proper subcontinuum with its base
point. A countable basis gives a compact exhaustion. For indecomposable
continua, Baire category makes each composant proper; paths remain within it.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Points sharing a proper compact connected subset with a chosen point. -/
def composant (x : X) : Set X :=
  {y | ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ K ≠ univ ∧ x ∈ K ∧ y ∈ K}

/-- Membership in a composant is symmetric. -/
theorem mem_composant_symm {x y : X} (h : y ∈ composant x) : x ∈ composant y := by
  obtain ⟨K, hKc, hK, hp, hx, hy⟩ := h
  exact ⟨K, hKc, hK, hp, hy, hx⟩

/-- In a nontrivial space every point belongs to its own composant. -/
theorem mem_composant_self [Nontrivial X] (x : X) : x ∈ composant x := by
  refine ⟨{x}, isCompact_singleton, isPreconnected_singleton, ?_, rfl, rfl⟩
  intro he
  obtain ⟨y, hy⟩ := exists_ne x
  exact hy (mem_singleton_iff.mp (he ▸ mem_univ y))

/-- A union of intersecting proper subcontinua is proper in an indecomposable space. -/
theorem IndecomposableSpace.union_ne_univ (h : IndecomposableSpace X) {A B : Set X}
    (hAc : IsCompact A) (hA : IsPreconnected A) (hAp : A ≠ univ)
    (hBc : IsCompact B) (hB : IsPreconnected B) (hBp : B ≠ univ) : A ∪ B ≠ univ := by
  intro he
  exact (h A B hAc hA hBc hB he).elim hAp hBp

/-- Sharing a composant is transitive in an indecomposable space. -/
theorem IndecomposableSpace.mem_composant_trans (h : IndecomposableSpace X) {x y z : X}
    (hxy : y ∈ composant x) (hyz : z ∈ composant y) : z ∈ composant x := by
  obtain ⟨A, hAc, hA, hAp, hx, hy⟩ := hxy
  obtain ⟨B, hBc, hB, hBp, hy', hz⟩ := hyz
  exact ⟨A ∪ B, hAc.union hBc, hA.union y hy hy' hB,
    h.union_ne_univ hAc hA hAp hBc hB hBp, Or.inl hx, Or.inr hz⟩

/-- Two composants that meet are equal. -/
theorem IndecomposableSpace.composant_eq_of_inter_nonempty (h : IndecomposableSpace X)
    {x y : X} (hxy : (composant x ∩ composant y).Nonempty) : composant x = composant y := by
  obtain ⟨z, hxz, hyz⟩ := hxy
  ext w
  constructor
  · intro hxw
    exact h.mem_composant_trans hyz (h.mem_composant_trans (mem_composant_symm hxz) hxw)
  · intro hyw
    exact h.mem_composant_trans hxz (h.mem_composant_trans (mem_composant_symm hyz) hyw)

/-- A component in a closed subset is closed, including the empty component convention. -/
theorem isClosed_connectedComponentIn_of_isClosed {F : Set X} (hF : IsClosed F) (x : X) :
    IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · apply closure_subset_iff_isClosed.mp
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset F x) hF)
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- Every composant of a nondegenerate compact connected Hausdorff space is dense. -/
theorem dense_composant [CompactSpace X] [T2Space X] [ConnectedSpace X] [Nontrivial X]
    (x : X) : Dense (composant x) := by
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  by_cases hxU : x ∈ U
  · exact ⟨x, hxU, mem_composant_self x⟩
  obtain ⟨y, hy⟩ := hUne
  obtain ⟨F, hFy, hFc, hFU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hy)
  let V := interior F
  have hyV : y ∈ V := mem_interior_iff_mem_nhds.mpr hFy
  have hVU : closure V ⊆ U := (closure_minimal interior_subset hFc).trans hFU
  have hxV : x ∉ V := fun hx ↦ hxU (hVU (subset_closure hx))
  obtain ⟨z, hzC, hzV⟩ := connectedComponentIn_diff_inter_closure_nonempty
    isPreconnected_univ isCompact_univ isOpen_interior ⟨y, trivial, hyV⟩
    (show x ∈ (univ : Set X) \ V from ⟨trivial, hxV⟩)
  let C := connectedComponentIn ((univ : Set X) \ V) x
  have hCc : IsCompact C :=
    (isClosed_connectedComponentIn_of_isClosed
      (isClosed_univ.inter isOpen_interior.isClosed_compl) x).isCompact
  have hCp : C ≠ univ := by
    intro he
    have hyC : y ∈ C := he ▸ mem_univ y
    exact (connectedComponentIn_subset _ x hyC).2 hyV
  exact ⟨z, hVU hzV, C, hCc, isPreconnected_connectedComponentIn, hCp,
    mem_connectedComponentIn ⟨trivial, hxV⟩, hzC⟩

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]

/-- The component used by a basis element in the compact composant exhaustion. -/
def composantPiece (x : X) (U : countableBasis X) : Set X :=
  connectedComponentIn (U.val)ᶜ x

omit [T2Space X] in
/-- Each composant-exhaustion piece is compact. -/
theorem isCompact_composantPiece (x : X) (U : countableBasis X) :
    IsCompact (composantPiece x U) :=
  (isClosed_connectedComponentIn_of_isClosed
    (isOpen_of_mem_countableBasis U.property).isClosed_compl x).isCompact

omit [CompactSpace X] [T2Space X] in
/-- No basis piece fills the space, since the basis element is nonempty. -/
theorem composantPiece_ne_univ (x : X) (U : countableBasis X) : composantPiece x U ≠ univ := by
  obtain ⟨u, hu⟩ := nonempty_of_mem_countableBasis U.property
  intro he
  have huc : u ∈ composantPiece x U := he ▸ mem_univ u
  exact connectedComponentIn_subset U.valᶜ x huc hu

/-- A composant is a countable union of proper compact connected sets. -/
theorem composant_eq_iUnion (x : X) : composant x = ⋃ U : countableBasis X, composantPiece x U := by
  ext y
  constructor
  · rintro ⟨K, hKc, hK, hKp, hxK, hyK⟩
    obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem K).mp hKp
    obtain ⟨U, hU, hzU, hUK⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
      (hKc.isClosed.isOpen_compl.mem_nhds hz)
    have hKU : K ⊆ Uᶜ := fun w hw hu ↦ hUK hu hw
    apply mem_iUnion.mpr
    exact ⟨⟨U, hU⟩, hK.subset_connectedComponentIn hxK hKU hyK⟩
  · intro hy
    obtain ⟨U, hyU⟩ := mem_iUnion.mp hy
    have hx : x ∈ U.valᶜ := by
      by_contra hx
      have hempty : composantPiece x U = ∅ := connectedComponentIn_eq_empty hx
      simp only [hempty, mem_empty_iff_false] at hyU
    exact ⟨composantPiece x U, isCompact_composantPiece x U, isPreconnected_connectedComponentIn,
      composantPiece_ne_univ x U, mem_connectedComponentIn hx, hyU⟩

/-- Every composant in a compact second-countable Hausdorff space is sigma compact. -/
theorem isSigmaCompact_composant (x : X) : IsSigmaCompact (composant x) := by
  rw [composant_eq_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ (isCompact_composantPiece x)

/-- Each composant has a G-delta complement, giving its F-sigma description. -/
theorem isGδ_compl_composant (x : X) : IsGδ (composant x)ᶜ := by
  rw [composant_eq_iUnion, compl_iUnion]
  exact IsGδ.iInter fun U ↦ (isCompact_composantPiece x U).isClosed.isOpen_compl.isGδ

/-- In an indecomposable continuum each composant has empty interior. -/
theorem IndecomposableSpace.interior_composant_eq_empty [PreconnectedSpace X]
    (h : IndecomposableSpace X) (x : X) : interior (composant x) = ∅ := by
  rw [composant_eq_iUnion]
  apply interior_iUnion_of_isClosed
  · intro U
    exact (isCompact_composantPiece x U).isClosed
  · intro U
    exact h.isNowhereDense (isCompact_composantPiece x U) isPreconnected_connectedComponentIn
      (composantPiece_ne_univ x U)

/-- Every composant of a nonempty indecomposable continuum is proper. -/
theorem IndecomposableSpace.composant_ne_univ [ConnectedSpace X]
    (h : IndecomposableSpace X) (x : X) : composant x ≠ univ := by
  intro he
  have hi := h.interior_composant_eq_empty x
  rw [he, interior_univ] at hi
  exact Set.univ_nonempty.ne_empty hi

omit [SecondCountableTopology X] in
/-- Every path stays in the composant of its initial endpoint. -/
theorem IndecomposableSpace.path_mem_composant [PreconnectedSpace X] [Nontrivial X]
    (h : IndecomposableSpace X) {x y : X} (p : Path x y) : y ∈ composant x := by
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  refine ⟨range p, isCompact_range p.continuous, (isConnected_range p.continuous).isPreconnected,
    ?_, ⟨0, p.source⟩, ⟨1, p.target⟩⟩
  intro he
  exact h.not_surjective_of_locallyConnected p.continuous (range_eq_univ.mp he)

/-- A nondegenerate compact second-countable indecomposable continuum is not path connected. -/
theorem IndecomposableSpace.not_pathPreconnectedSpace [ConnectedSpace X] [Nontrivial X]
    (h : IndecomposableSpace X) : ¬PathPreconnectedSpace X := by
  intro hp
  let x : X := Classical.choice inferInstance
  apply h.composant_ne_univ x
  apply eq_univ_of_forall
  intro y
  obtain ⟨p⟩ := PathPreconnectedSpace.joined x y
  exact h.path_mem_composant p

end TopologyByExample
