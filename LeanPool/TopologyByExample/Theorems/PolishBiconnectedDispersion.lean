/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompactBiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.CountableDispersionSet

/-!
# Countable dispersion sets in Polish biconnected spaces

Every Polish biconnected space has a countable subset with totally disconnected
complement. The proof selects the unique nondegenerate component after each
countable deletion. Second countability gives a least ambient closure among
these components. A countable separator of that component contradicts
minimality. The countable dispersion set need not be closed.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Topology TopologicalSpace

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [BiconnectedSpace X]

private theorem exists_maximal_component_of_countable_compl_not_totallyDisconnected
    {A : Set X} (hA : A.Countable) (hnt : ¬IsTotallyDisconnected Aᶜ) :
    ∃ C : Set X, C ⊆ Aᶜ ∧ IsGδ C ∧ IsPreconnected C ∧ C.Nontrivial ∧
      ∀ B : Set X, B ⊆ Aᶜ → IsPreconnected B → B.Nontrivial → B ⊆ C := by
  classical
  rw [IsTotallyDisconnected] at hnt
  push Not at hnt
  obtain ⟨B, hBA, hBc, hBn⟩ := hnt
  obtain ⟨x, hx⟩ := hBn.nonempty
  let C := connectedComponentIn Aᶜ x
  have hBC : B ⊆ C := hBc.subset_connectedComponentIn hx hBA
  have hCn : C.Nontrivial := hBn.mono hBC
  have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCg : IsGδ C := by
    obtain ⟨F, hF, hFeq⟩ := IsInducing.subtypeVal.image_eq_isClosed_inter_range
      (s := connectedComponent (⟨x, hBA hx⟩ : (Aᶜ : Set X))) isClosed_connectedComponent
    dsimp [C]
    rw [connectedComponentIn_eq_image (hBA hx), hFeq, Subtype.range_coe]
    exact hF.isGδ.inter hA.isGδ_compl
  refine ⟨C, connectedComponentIn_subset _ _, hCg, hCc, hCn, ?_⟩
  intro E hEA hEc hEn
  have hEC : (E ∩ C).Nonempty := by
    by_contra h
    have hdisj : Disjoint E C := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    exact (BiconnectedSpace.subsingleton_or_subsingleton hEc hCc hdisj).elim
      hEn.not_subsingleton hCn.not_subsingleton
  obtain ⟨z, hzE, hzC⟩ := hEC
  have heq : connectedComponentIn Aᶜ z = C := (connectedComponentIn_eq hzC).symm
  rw [← heq]
  exact hEc.subset_connectedComponentIn hzE hEA

/-- Every Polish biconnected space admits a countable dispersion set. No
closedness is asserted for this set. -/
theorem exists_countable_dispersion_set_of_polishSpace_biconnected :
    ∃ D : Set X, D.Countable ∧ IsTotallyDisconnected Dᶜ := by
  classical
  by_contra h
  have hnt : ∀ A : Set X, A.Countable → ¬IsTotallyDisconnected Aᶜ := by
    intro A hA hAt
    exact h ⟨A, hA, hAt⟩
  let I := {A : Set X // A.Countable}
  choose C hCA hCg hCc hCn hCmax using fun A : I ↦
    exists_maximal_component_of_countable_compl_not_totallyDisconnected A.property
      (hnt A.val A.property)
  have hmono : ∀ A B : I, A.val ⊆ B.val → C B ⊆ C A := by
    intro A B hAB
    exact hCmax A (C B) ((hCA B).trans (compl_subset_compl.mpr hAB)) (hCc B) (hCn B)
  obtain ⟨J, hJc, hJ⟩ := isOpen_iUnion_countable
    (fun A : I ↦ (closure (C A))ᶜ) fun _ ↦ isClosed_closure.isOpen_compl
  let A : I := ⟨⋃ B ∈ J, B.val, hJc.biUnion fun B _ ↦ B.property⟩
  have hleast : ∀ B : I, closure (C A) ⊆ closure (C B) := by
    intro B x hx
    by_contra hxB
    have hxU : x ∈ ⋃ B : I, (closure (C B))ᶜ := mem_iUnion.mpr ⟨B, hxB⟩
    rw [← hJ] at hxU
    obtain ⟨B', hB'J, hxB'⟩ := mem_iUnion₂.mp hxU
    apply hxB'
    apply closure_mono (hmono B' A ?_) hx
    intro y hy
    exact mem_iUnion₂.mpr ⟨B', hB'J, hy⟩
  let : PolishSpace (C A) := (hCg A).polishSpace
  let : BiconnectedSpace (C A) := biconnectedSpace_of_isPreconnected (hCc A)
  let : Nontrivial (C A) := (hCn A).coe_sort
  obtain ⟨S, ⟨_, U, V, hUo, hVo, hUV, hUn, hVn, hcov⟩, hSc⟩ :=
    exists_countable_closedSeparator_of_polishSpace_biconnected (X := C A)
  let B : I := ⟨A.val ∪ Subtype.val '' S, A.property.union (hSc.image _)⟩
  have hCB : C B ⊆ C A := hmono A B subset_union_left
  let E : Set (C A) := Subtype.val ⁻¹' C B
  have hEimage : Subtype.val '' E = C B := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hCB]
  have hEc : IsPreconnected E := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [hEimage]
    exact hCc B
  have hEcov : E ⊆ U ∪ V := by
    intro x hx
    rw [hcov]
    intro hxS
    exact hCA B hx (Or.inr ⟨x, hxS, rfl⟩)
  have hcontr : ∀ W : Set (C A), IsOpen W → W.Nonempty → Disjoint E W → False := by
    intro W hWo hWn hEW
    obtain ⟨O, hOo, hOW⟩ := isOpen_induced_iff.mp hWo
    obtain ⟨x, hxW⟩ := hWn
    have hCO : C B ⊆ Oᶜ := by
      intro y hy hyO
      have hyW : (⟨y, hCB hy⟩ : C A) ∈ W := by
        rw [← hOW]
        exact hyO
      exact disjoint_left.mp hEW hy hyW
    have hxcl : x.val ∈ closure (C B) := hleast B (subset_closure x.property)
    have hxO : x.val ∈ O := by
      change x ∈ Subtype.val ⁻¹' O
      rwa [hOW]
    exact closure_minimal hCO hOo.isClosed_compl hxcl hxO
  rcases hEc.subset_or_subset hUo hVo hUV hEcov with hEU | hEV
  · exact hcontr V hVo hVn (hUV.mono_left hEU)
  · exact hcontr U hUo hUn (hUV.symm.mono_left hEV)

/-- Every Polish biconnected space has a countable dispersion set. -/
instance (priority := 100) hasCountableDispersionSet_of_polishSpace_biconnected :
    HasCountableDispersionSet X :=
  ⟨exists_countable_dispersion_set_of_polishSpace_biconnected⟩

end TopologyByExample
