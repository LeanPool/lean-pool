/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.WhitneyBlockCycles

/-!
# Transport of generalized Whitney block cycles

Component ranks, boundary contacts, transport of connected restrictions,
and invariance of intrinsic block families under matroid isomorphisms.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
section WhitneyIncidentComponentRank
variable {V E : Type*} [Fintype V] [DecidableEq E]
omit [DecidableEq E] in
theorem whitney_incident_rank_eq_card_sub_components
    (G : Network V E) (S : Finset E) :
    G.edgeRank S = (incidentVerticesFinset G S).card -
      Nat.card
        (Network.connectivityGraph ((G.incidentSubnetwork S).restrictEdges
          Finset.univ)).ConnectedComponent := by
  classical
  rw [← whitney_incidentSubnetwork_rank_univ G S, Network.edgeRank_eq_card_sub_components]
  simp
end WhitneyIncidentComponentRank
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyComponentEdgeConfinement
variable {V E : Type*}
theorem whitney_component_tail_mem_iff_head_mem
    (G : Network V E)
    (C : G.connectivityGraph.ConnectedComponent) (e : E) :
    G.tail e ∈ C.supp ↔ G.head e ∈ C.supp := by
  classical
  by_cases h : G.tail e = G.head e
  · rw [h]
  · exact C.mem_supp_congr_adj (show G.connectivityGraph.Adj (G.tail e) (G.head e) from ⟨h,
      Or.inl ⟨e, rfl, rfl⟩⟩)
end WhitneyComponentEdgeConfinement
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyComponentBoundary
variable {V E : Type*}
theorem whitney_component_edge_boundary_empty
    (G : Network V E)
    (C : G.connectivityGraph.ConnectedComponent) :
    G.edgePartBoundary {e : E | G.tail e ∈ C.supp} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro v ⟨⟨e, he, hev⟩, ⟨f, hf, hfv⟩⟩
  change G.tail e ∈ C.supp at he
  change G.tail f ∉ C.supp at hf
  have hv : v ∈ C.supp := by
    rcases hev with ht | hh
    · exact ht ▸ he
    · exact hh ▸ (whitney_component_tail_mem_iff_head_mem G C e).mp he
  apply hf
  rcases hfv with ht | hh
  · exact ht.symm ▸ hv
  · exact (whitney_component_tail_mem_iff_head_mem G C f).mpr (hh.symm ▸ hv)
end WhitneyComponentBoundary
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyComponentIncidentSupport
variable {V E : Type*}
theorem whitney_component_edgePartVertices_eq_support
    (G : Network V E)
    (C : G.connectivityGraph.ConnectedComponent)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v) :
    G.edgePartVertices {e : E | G.tail e ∈ C.supp} = C.supp := by
  ext v
  constructor
  · rintro ⟨e, he, ht | hh⟩
    · exact ht ▸ he
    · exact hh ▸ (whitney_component_tail_mem_iff_head_mem G C e).mp he
  · intro hv
    obtain ⟨e, ht | hh⟩ := hi v
    · exact ⟨e, show G.tail e ∈ C.supp from ht.symm ▸ hv, Or.inl ht⟩
    · exact ⟨e, (whitney_component_tail_mem_iff_head_mem G C e).mpr (hh.symm ▸ hv), Or.inr hh⟩
end WhitneyComponentIncidentSupport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyComponentExternalBoundary
variable {V E : Type*} [Fintype V]
theorem whitney_component_external_boundary
    (G : Network V E) (S : Finset E)
    (C : (G.incidentSubnetwork S).connectivityGraph.ConnectedComponent) :
    G.edgePartBoundary (Set.image Subtype.val {e : ↥S | (G.incidentSubnetwork S).tail e ∈ C.supp}) ⊆
      G.edgePartBoundary (S : Set E) := by
  classical
  let K := G.incidentSubnetwork S
  let T : Set (↥S) := {e | K.tail e ∈ C.supp}
  change G.edgePartBoundary (Set.image Subtype.val T) ⊆ _
  apply whitney_subpartition_boundary_subset_of_disjoint G (Set.image Subtype.val T) (Set.image
      Subtype.val Tᶜ) (S : Set E)
  · ext e
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact i.property
    · intro he
      by_cases ht : (⟨e, he⟩ : ↥S) ∈ T
      · exact Or.inl ⟨⟨e, he⟩, ht, rfl⟩
      · exact Or.inr ⟨⟨e, he⟩, ht, rfl⟩
  · rw [← whitney_incident_edgePartVertices_image G S T,
      ← whitney_incident_edgePartVertices_image G S Tᶜ]
    apply Set.disjoint_left.mpr
    rintro w ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy : y = x := Subtype.ext he
    subst y
    have hm : x ∈ K.edgePartBoundary T := ⟨hx, hy⟩
    have hb : K.edgePartBoundary T = ∅ := whitney_component_edge_boundary_empty K C
    rw [hb] at hm
    exact hm
end WhitneyComponentExternalBoundary
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyTwoExternalContacts
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
omit [Fintype E] in
theorem whitney_boundary_exists_two_contacts [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Set E) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ∃ a b : V, a ∈ G.edgePartBoundary S ∧ b ∈ G.edgePartBoundary S ∧ a ≠ b := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨e, he⟩ := hS
  have hn := whitney_boundary_not_subset_singleton_of_connected G hc S ⟨e, he⟩ hSc (G.tail e)
  have ha : ∃ a : V, a ∈ G.edgePartBoundary S := by
    by_contra h
    apply hn
    intro v hv
    exact False.elim (h ⟨v, hv⟩)
  obtain ⟨a, ha⟩ := ha
  have hb : ∃ b : V, b ∈ G.edgePartBoundary S ∧ a ≠ b := by
    by_contra h
    apply whitney_boundary_not_subset_singleton_of_connected G hc S ⟨e, he⟩ hSc a
    intro v hv
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    exact h ⟨v, hv, Ne.symm hne⟩
  obtain ⟨b, hb, hab⟩ := hb
  exact ⟨a, b, ha, hb, hab⟩
end WhitneyTwoExternalContacts
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyComponentTwoContacts
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
omit [Fintype E] in
theorem whitney_component_exists_two_contacts [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Finset E) (hSc : (S : Set E)ᶜ.Nonempty)
    (C : (G.incidentSubnetwork S).connectivityGraph.ConnectedComponent) :
    ∃ a b : V,
      a ∈ G.edgePartBoundary (Set.image Subtype.val {e : ↥S | (G.incidentSubnetwork S).tail e ∈
          C.supp}) ∧
      b ∈ G.edgePartBoundary (Set.image Subtype.val {e : ↥S | (G.incidentSubnetwork S).tail e ∈
          C.supp}) ∧ a ≠ b := by
  classical
  let := Fintype.ofFinite E
  let K := G.incidentSubnetwork S
  let T : Set E := Set.image Subtype.val {e : ↥S | K.tail e ∈ C.supp}
  change ∃ a b : V, a ∈ G.edgePartBoundary T ∧ b ∈ G.edgePartBoundary T ∧ a ≠ b
  obtain ⟨v, hv⟩ := C.nonempty_supp
  obtain ⟨e, he, ht | hh⟩ := (mem_incidentVerticesFinset G S v.val).mp v.property
  · have htail : K.tail ⟨e, he⟩ = v := Subtype.ext ht
    have hT : T.Nonempty := ⟨e, ⟨⟨e, he⟩, by change K.tail ⟨e, he⟩ ∈ C.supp; rw [htail]; exact hv,
        rfl⟩⟩
    apply whitney_boundary_exists_two_contacts G hc T hT
    obtain ⟨f, hf⟩ := hSc
    exact ⟨f, fun ⟨i, _, hi⟩ => hf (hi ▸ i.property)⟩
  · have hhead : K.head ⟨e, he⟩ = v := Subtype.ext hh
    have ht : K.tail ⟨e, he⟩ ∈ C.supp := (whitney_component_tail_mem_iff_head_mem K C ⟨e,
        he⟩).mpr (hhead.symm ▸ hv)
    have hT : T.Nonempty := ⟨e, ⟨⟨e, he⟩, ht, rfl⟩⟩
    apply whitney_boundary_exists_two_contacts G hc T hT
    obtain ⟨f, hf⟩ := hSc
    exact ⟨f, fun ⟨i, _, hi⟩ => hf (hi ▸ i.property)⟩
end WhitneyComponentTwoContacts
end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie.Matroides

section WhitneyComponentSupportContacts

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_component_support_exists_two_contacts [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Finset E) (hSc : (S : Set E)ᶜ.Nonempty)
    (C : (G.incidentSubnetwork S).connectivityGraph.ConnectedComponent) :
    ∃ a b : ↥(incidentVerticesFinset G S),
      a ∈ C.supp ∧ b ∈ C.supp ∧
      a.val ∈ G.edgePartBoundary (S : Set E) ∧
      b.val ∈ G.edgePartBoundary (S : Set E) ∧ a ≠ b := by
  let := Fintype.ofFinite E
  classical
  let K := G.incidentSubnetwork S
  let T : Set (↥S) := {e | K.tail e ∈ C.supp}
  obtain ⟨a, b, ha, hb, hab⟩ := whitney_component_exists_two_contacts G hc S hSc C
  have hsub := whitney_component_external_boundary G S C
  have hs : G.edgePartVertices (Set.image Subtype.val T) = Set.image Subtype.val C.supp := by
    rw [← whitney_incident_edgePartVertices_image G S T]
    rw [whitney_component_edgePartVertices_eq_support K C]
    intro v
    obtain ⟨e, he, ht | hh⟩ := (mem_incidentVerticesFinset G S v.val).mp v.property
    · exact ⟨⟨e, he⟩, Or.inl (Subtype.ext ht)⟩
    · exact ⟨⟨e, he⟩, Or.inr (Subtype.ext hh)⟩
  have haV : a ∈ G.edgePartVertices (Set.image Subtype.val T) := ha.1
  have hbV : b ∈ G.edgePartVertices (Set.image Subtype.val T) := hb.1
  rw [hs] at haV hbV
  obtain ⟨x, hx, hxa⟩ := haV
  obtain ⟨y, hy, hyb⟩ := hbV
  refine ⟨x, y, hx, hy, ?_, ?_, ?_⟩
  · rw [hxa]; exact hsub ha
  · rw [hyb]; exact hsub hb
  · intro hxy
    apply hab
    exact hxa.symm.trans ((congrArg Subtype.val hxy).trans hyb)

end WhitneyComponentSupportContacts

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyComponentBoundaryCard
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
omit [Fintype E] in
theorem whitney_component_boundary_card_lower_bound [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Finset E) (hSc : (S : Set E)ᶜ.Nonempty) :
    2 * Nat.card (G.incidentSubnetwork S).connectivityGraph.ConnectedComponent ≤
      (G.edgePartBoundary (S : Set E)).ncard := by
  classical
  let := Fintype.ofFinite E
  let K := G.incidentSubnetwork S
  have h := fun C : K.connectivityGraph.ConnectedComponent =>
    whitney_component_support_exists_two_contacts G hc S hSc C
  choose x y hx hy hxb hyb hxy using h
  have hunique (C D : K.connectivityGraph.ConnectedComponent)
      (a b : ↥(incidentVerticesFinset G S))
      (ha : a ∈ C.supp) (hb : b ∈ D.supp) (hab : a.val = b.val) : C = D := by
    have he : a = b := Subtype.ext hab
    subst b
    exact ((C.mem_supp_iff a).mp ha).symm.trans ((D.mem_supp_iff a).mp hb)
  let p : K.connectivityGraph.ConnectedComponent × Bool → G.edgePartBoundary (S : Set E) :=
    fun z => if z.2 then ⟨(x z.1).val, hxb z.1⟩ else ⟨(y z.1).val, hyb z.1⟩
  have hp : Function.Injective p := by
    rintro ⟨C, b⟩ ⟨D, d⟩ he
    have hv := congrArg Subtype.val he
    have hC : C = D := by
      cases b <;> cases d
      · exact hunique C D (y C) (y D) (hy C) (hy D) (by simpa [p] using hv)
      · exact hunique C D (y C) (x D) (hy C) (hx D) (by simpa [p] using hv)
      · exact hunique C D (x C) (y D) (hx C) (hy D) (by simpa [p] using hv)
      · exact hunique C D (x C) (x D) (hx C) (hx D) (by simpa [p] using hv)
    subst D
    cases b <;> cases d
    · rfl
    · exact False.elim (hxy C (Subtype.ext (by simpa [p] using hv.symm)))
    · exact False.elim (hxy C (Subtype.ext (by simpa [p] using hv)))
    · rfl
  have hn := Fintype.card_le_of_injective p hp
  rw [Fintype.card_prod] at hn
  have hcardC : Nat.card K.connectivityGraph.ConnectedComponent
      = Fintype.card K.connectivityGraph.ConnectedComponent := Nat.card_eq_fintype_card
  have hcardB : Nat.card (G.edgePartBoundary (S : Set E))
      = Fintype.card (G.edgePartBoundary (S : Set E)) := Nat.card_eq_fintype_card
  rw [← hcardC, ← hcardB] at hn
  simpa only [Fintype.card_bool, Nat.card_coe_set_eq, Nat.mul_comm, K] using hn
end WhitneyComponentBoundaryCard
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyIncidentComponentRankDirect
variable {V E : Type*}
theorem whitney_connectivityGraph_restrictEdges_univ [Fintype E]
    (G : Network V E) :
    (G.restrictEdges Finset.univ).connectivityGraph = G.connectivityGraph := by
  ext a b
  change (a ≠ b ∧ (G.restrictEdges Finset.univ).Adj a b) ↔ (a ≠ b ∧ G.Adj a b)
  constructor
  · rintro ⟨hne, h | h⟩
    · obtain ⟨e, ht, hh⟩ := h
      exact ⟨hne, Or.inl ⟨e.val, ht, hh⟩⟩
    · obtain ⟨e, ht, hh⟩ := h
      exact ⟨hne, Or.inr ⟨e.val, ht, hh⟩⟩
  · rintro ⟨hne, h | h⟩
    · obtain ⟨e, ht, hh⟩ := h
      exact ⟨hne, Or.inl ⟨⟨e, Finset.mem_univ e⟩, ht, hh⟩⟩
    · obtain ⟨e, ht, hh⟩ := h
      exact ⟨hne, Or.inr ⟨⟨e, Finset.mem_univ e⟩, ht, hh⟩⟩

theorem whitney_incident_rank_eq_card_sub_components_direct
    [Fintype V] (G : Network V E) (S : Finset E) :
    G.edgeRank S = (incidentVerticesFinset G S).card -
      Nat.card (G.incidentSubnetwork S).connectivityGraph.ConnectedComponent := by
  classical
  rw [whitney_incident_rank_eq_card_sub_components, whitney_connectivityGraph_restrictEdges_univ]

end WhitneyIncidentComponentRankDirect
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyComponentCountBound
variable {V E : Type*} [Fintype V]
theorem whitney_component_count_le_vertices (G : Network V E) :
    Nat.card G.connectivityGraph.ConnectedComponent ≤ Fintype.card V := by
  classical
  have hs : Function.Surjective G.connectivityGraph.connectedComponentMk := by
    intro C
    obtain ⟨v, hv⟩ := C.nonempty_supp
    exact ⟨v, (C.mem_supp_iff v).mp hv⟩
  have hn := Fintype.card_le_of_surjective G.connectivityGraph.connectedComponentMk hs
  simpa only [Nat.card_eq_fintype_card] using hn

end WhitneyComponentCountBound
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyGeneralPartitionLambda
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
theorem whitney_lambda_add_components_eq_boundary
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hA : A.Nonempty)
    (hcG : ∀ u v, (G.incidentSubnetwork Finset.univ).Reaches u v) :
    matroidLambda G.graphicMatroid (A : Set E) +
      Nat.card (G.incidentSubnetwork A).connectivityGraph.ConnectedComponent +
      Nat.card (G.incidentSubnetwork B).connectivityGraph.ConnectedComponent =
      (G.edgePartBoundary (A : Set E)).ncard + 1 := by
  classical
  have hcomp : Finset.univ \ A = B := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro he
      have hm : e ∈ A ∪ B := by rw [hu]; exact Finset.mem_univ e
      exact (Finset.mem_union.mp hm).resolve_left he
    · intro he ha
      exact (Finset.disjoint_left.mp hd) ha he
  have hv : incidentVerticesFinset G A ∪ incidentVerticesFinset G B =
      incidentVerticesFinset G Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem_incidentVerticesFinset]
    constructor
    · rintro (⟨e, _, he⟩ | ⟨e, _, he⟩)
      · exact ⟨e, Finset.mem_univ e, he⟩
      · exact ⟨e, Finset.mem_univ e, he⟩
    · rintro ⟨e, he, hv⟩
      rw [← hu] at he
      rcases Finset.mem_union.mp he with ha | hb
      · exact Or.inl ⟨e, ha, hv⟩
      · exact Or.inr ⟨e, hb, hv⟩
  have hcard := Finset.card_union_add_card_inter (incidentVerticesFinset G A)
      (incidentVerticesFinset G B)
  rw [hv] at hcard
  have hboundary : (G.edgePartBoundary (A : Set E)).ncard =
      (incidentVerticesFinset G A ∩ incidentVerticesFinset G B).card := by
    rw [whitney_partition_boundary_eq_inter G A B hu hd, ← Finset.coe_inter, Set.ncard_coe_finset]
  have ha := whitney_incident_rank_eq_card_sub_components_direct G A
  have hb := whitney_incident_rank_eq_card_sub_components_direct G B
  have hca := whitney_component_count_le_vertices (G.incidentSubnetwork A)
  have hcb := whitney_component_count_le_vertices (G.incidentSubnetwork B)
  rw [Fintype.card_coe] at hca hcb
  have hU : (Finset.univ : Finset E).Nonempty := hA.mono (Finset.subset_univ A)
  have hg := whitney_incident_rank_of_connected G Finset.univ hU hcG
  obtain ⟨e, he⟩ := hA
  have hpU : 0 < (incidentVerticesFinset G Finset.univ).card := Finset.card_pos.mpr ⟨G.tail e,
      (mem_incidentVerticesFinset G Finset.univ _).mpr ⟨e, Finset.mem_univ e, Or.inl rfl⟩⟩
  have hl := matroidLambda_add_rank G.graphicMatroid (A : Set E) (by simp)
  have hground : G.graphicMatroid.E = (Finset.univ : Finset E) := by simp
  have hcompl : G.graphicMatroid.E \ (A : Set E) = (B : Set E) := by
    rw [hground, ← hcomp, Finset.coe_sdiff]
  rw [hcompl, hground, G.graphicMatroid_natRank, G.graphicMatroid_natRank,
      G.graphicMatroid_natRank] at hl
  omega

end WhitneyGeneralPartitionLambda
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyExactSeparationContacts
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
theorem whitney_exactSeparation_connected_complement
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B : Finset E) (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hcA : ∀ u v, (G.incidentSubnetwork A).Reaches u v)
    (hcG : ∀ u v, (G.incidentSubnetwork Finset.univ).Reaches u v)
    (hl : matroidLambda G.graphicMatroid (A : Set E) = 1) :
    (∀ u v, (G.incidentSubnetwork B).Reaches u v) ∧
      (G.edgePartBoundary (A : Set E)).ncard = 2 := by
  classical
  have hcomp : (B : Set E) = (A : Set E)ᶜ := by
    ext e
    change e ∈ B ↔ e ∉ A
    constructor
    · intro hb ha
      exact Finset.disjoint_left.mp hd ha hb
    · intro ha
      have he : e ∈ A ∪ B := by rw [hu]; exact Finset.mem_univ e
      exact (Finset.mem_union.mp he).resolve_left ha
  have hAc : ((B : Set E)ᶜ).Nonempty := by
    rw [hcomp, compl_compl]
    obtain ⟨e, he⟩ := hA
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hA
  obtain ⟨f, hf⟩ := hB
  let a : ↥(incidentVerticesFinset G A) := ⟨G.tail e, (mem_incidentVerticesFinset G A _).mpr ⟨e,
      he, Or.inl rfl⟩⟩
  let b : ↥(incidentVerticesFinset G B) := ⟨G.tail f, (mem_incidentVerticesFinset G B _).mpr ⟨f,
      hf, Or.inl rfl⟩⟩
  let : Nonempty ↥(incidentVerticesFinset G A) := ⟨a⟩
  have hconnA : (G.incidentSubnetwork A).connectivityGraph.Connected := by
    constructor
    intro u v
    exact ((G.incidentSubnetwork A).connectivityGraph_reachable u v).mpr (hcA u v)
  have hnA := SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconnA
  have hnBpos : 0 < Nat.card (G.incidentSubnetwork B).connectivityGraph.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨(G.incidentSubnetwork
        B).connectivityGraph.connectedComponentMk b⟩
  have hsum := whitney_lambda_add_components_eq_boundary G A B hu hd ⟨e, he⟩ hcG
  rw [hl, hnA] at hsum
  have hbound := whitney_component_boundary_card_lower_bound G hc B hAc
  rw [hcomp, G.edgePartBoundary_compl] at hbound
  have hnB : Nat.card (G.incidentSubnetwork B).connectivityGraph.ConnectedComponent = 1 := by omega
  have hconnB := SimpleGraph.card_connectedComponent_eq_one_iff.mp hnB
  refine ⟨?_, by omega⟩
  intro u v
  exact ((G.incidentSubnetwork B).connectivityGraph_reachable u v).mp (hconnB.preconnected u v)

end WhitneyExactSeparationContacts
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyPieceConnectivityTransport
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F]
omit [Fintype E] [Fintype F] in
theorem whitney_incident_connected_map_iff [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (S : Finset E) :
    MatroidCircuitConnected (G.incidentSubnetwork S).graphicMatroid ↔
      MatroidCircuitConnected (H.incidentSubnetwork (S.map f.toEmbedding)).graphicMatroid := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  rw [← incidentSubnetwork_matroid_equiv G H f hm S]
  exact (matroid_mapEmbedding_connected_iff _ (whitneyLocalEdgeEquiv f S).toEmbedding).symm

omit [Fintype E] [Fintype F] in
theorem whitney_blockCandidate_map_iff [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (S : Finset E) :
    G.IsGraphicBlockCandidate S ↔ H.IsGraphicBlockCandidate (S.map f.toEmbedding) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  rw [G.isGraphicBlockCandidate_iff_restrict_connected,
    H.isGraphicBlockCandidate_iff_restrict_connected,
    ← G.incidentSubnetwork_connected_iff_restrict,
    ← H.incidentSubnetwork_connected_iff_restrict,
    whitney_incident_connected_map_iff G H f hm S]
  simp

end WhitneyPieceConnectivityTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyBlockCandidateReachability
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
omit [DecidableEq E] [Fintype E] in
theorem whitney_blockCandidate_reaches [Finite E]
    (G : Network V E) (S : Finset E) (hS : G.IsGraphicBlockCandidate S) :
    ∀ u v, (G.incidentSubnetwork S).Reaches u v := by
  classical
  let := Fintype.ofFinite E
  have hm := (G.isGraphicBlockCandidate_iff_restrict_connected S).mp hS
  have hc := (G.incidentSubnetwork_connected_iff_restrict S).mpr hm.2
  apply (G.incidentSubnetwork S).reaches_all_of_graphicMatroid_connected _ hc
  intro w
  obtain ⟨e, he, hw⟩ := (mem_incidentVerticesFinset G S w.val).mp w.property
  refine ⟨⟨e, he⟩, ?_⟩
  rcases hw with ht | hh
  · exact Or.inl (Subtype.ext ht)
  · exact Or.inr (Subtype.ext hh)

end WhitneyBlockCandidateReachability
end Theorie.Reseaux
namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyUniversalIncidentConnectivity
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
theorem whitney_incident_univ_reaches
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid) :
    ∀ u v, (G.incidentSubnetwork Finset.univ).Reaches u v := by
  classical
  apply (G.incidentSubnetwork Finset.univ).reaches_all_of_graphicMatroid_connected
  · intro w
    obtain ⟨e, he, hw⟩ := (mem_incidentVerticesFinset G Finset.univ w.val).mp w.property
    refine ⟨⟨e, he⟩, ?_⟩
    rcases hw with ht | hh
    · exact Or.inl (Subtype.ext ht)
    · exact Or.inr (Subtype.ext hh)
  · apply (G.incidentSubnetwork_connected_iff_restrict Finset.univ).mpr
    have heq : ((Finset.univ : Finset E) : Set E) = G.graphicMatroid.E := by simp
    rw [heq, Matroid.restrict_ground_eq_self]
    exact hc

end WhitneyUniversalIncidentConnectivity
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyTwoContactPieceTransport
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F]
theorem whitney_twoContact_piece_map
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Finset E) (hS : G.IsGraphicBlockCandidate S)
    (hT : (Finset.univ \ S).Nonempty)
    (a b : V) (hab : a ≠ b)
    (hb : G.edgePartBoundary (S : Set E) = ({a, b} : Set V)) :
    H.IsGraphicBlockCandidate (S.map f.toEmbedding) ∧
      (∀ u v, (H.incidentSubnetwork (Finset.univ \ S.map f.toEmbedding)).Reaches u v) ∧
      ∃ x y : W, x ≠ y ∧
        H.edgePartBoundary (S.map f.toEmbedding : Set F) = ({x, y} : Set W) := by
  classical
  let P := S.map f.toEmbedding
  let Q := Finset.univ \ P
  have hcH : MatroidCircuitConnected H.graphicMatroid := by
    rw [← hm]
    exact (matroid_mapEmbedding_connected_iff _ f.toEmbedding).mpr hc
  have hp : H.IsGraphicBlockCandidate P :=
    (whitney_blockCandidate_map_iff G H f hm S).mp hS
  have hlG := whitney_lambda_eq_one_of_two_contacts G hc S hS.1 hT a b hab hb
  have hlH : matroidLambda H.graphicMatroid (P : Set F) = 1 := by
    rw [show (P : Set F) = Set.image f (S : Set E) from Finset.coe_map f.toEmbedding S,
        ← whitney_lambda_image_eq G H f hm]
    exact hlG
  have hu : P ∪ Q = Finset.univ := by
    ext e
    simp [Q]
  have hd : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro e he hq
    exact (Finset.mem_sdiff.mp hq).2 he
  have hq : Q.Nonempty := by
    obtain ⟨e, he⟩ := hT
    refine ⟨f e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hmem
    obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hmem
    have hze : z = e := f.injective heq
    exact (Finset.mem_sdiff.mp he).2 (hze ▸ hz)
  obtain ⟨hcQ, hn⟩ := whitney_exactSeparation_connected_complement H hcH P Q hu hd hp.1 hq
    (whitney_blockCandidate_reaches H P hp) (whitney_incident_univ_reaches H hcH) hlH
  exact ⟨hp, hcQ, Set.ncard_eq_two.mp hn⟩

end WhitneyTwoContactPieceTransport
end Theorie.Reseaux
namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyRestrictedComponentTransport
variable {V W E F : Type*} [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq F]
theorem whitney_restricted_maximalConnectedRestriction_map_iff
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (A P : Finset E) :
    IsMaximalConnectedRestriction (G.graphicMatroid ↾ (A : Set E)) (P : Set E) ↔
      IsMaximalConnectedRestriction
        (H.graphicMatroid ↾ (A.map f.toEmbedding : Set F))
        (P.map f.toEmbedding : Set F) := by
  have h := whitney_maximalConnectedRestriction_mapEquiv_iff
    (G.graphicMatroid ↾ (A : Set E)) f (P : Set E)
  rw [matroid_mapEquiv_restrict_eq, hm] at h
  rw [Finset.coe_map, Finset.coe_map]
  exact h

end WhitneyRestrictedComponentTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyTransportedPieceCycle
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F]
theorem whitney_generalizedBlockCycle_of_transported_piece
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (P : Finset E) (hp : G.IsGraphicBlockCandidate P)
    (hq : (Finset.univ \ P).Nonempty)
    (a b : V) (hab : a ≠ b)
    (hb : G.edgePartBoundary (P : Set E) = ({a, b} : Set V)) :
    ∃ x y : W, WhitneyGeneralizedBlockCycle H
      (P.map f.toEmbedding) (Finset.univ \ P.map f.toEmbedding) x y := by
  classical
  let A := P.map f.toEmbedding
  let B := Finset.univ \ A
  have hcH : MatroidCircuitConnected H.graphicMatroid := by
    rw [← hm]
    exact (matroid_mapEmbedding_connected_iff _ f.toEmbedding).mpr hc
  obtain ⟨hA, _, x, y, hxy, hbH⟩ :=
    whitney_twoContact_piece_map G H f hm hc P hp hq a b hab hb
  have hu : A ∪ B = Finset.univ := by
    ext e
    simp [B]
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact (Finset.mem_sdiff.mp hf).2 he
  have hB : B.Nonempty := by
    obtain ⟨e, he⟩ := hq
    refine ⟨f e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hmem
    obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hmem
    have hze : z = e := f.injective heq
    exact (Finset.mem_sdiff.mp he).2 (hze ▸ hz)
  exact ⟨x, y, whitney_generalizedBlockCycle_exists H hcH A B hu hd hA.1 hB x y hbH.le⟩

end WhitneyTransportedPieceCycle
end Theorie.Reseaux
namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyGraphicReferenceChange
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
theorem whitney_generalizedBlockCycle_referenceChange_iff
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B P Q : Finset E) (a b : V)
    (h : WhitneyGeneralizedBlockCycle G A B a b)
    (hP : IsMaximalConnectedRestriction (G.graphicMatroid ↾ (A : Set E)) (P : Set E)) :
    (IsMaximalConnectedRestriction (G.graphicMatroid ↾ (A : Set E)) (Q : Set E) ∨
      IsMaximalConnectedRestriction (G.graphicMatroid ↾ (B : Set E)) (Q : Set E)) ↔
    (Q = P ∨ IsMaximalConnectedRestriction
      (G.graphicMatroid ↾ ((Finset.univ \ P : Finset E) : Set E)) (Q : Set E)) := by
  classical
  obtain ⟨hu, hd, hab, hi, hA, hB⟩ := h
  obtain ⟨hneA, _, hbA⟩ := whitney_blockChain_properties G A a b hA
  obtain ⟨hneB, _, _⟩ := whitney_blockChain_properties G B b a hB
  obtain ⟨hPA, hp, u, v, huv, hbP⟩ := whitney_blockChain_intrinsic_component G A a b hA P hP
  have hBc : Finset.univ \ A = B := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro he
      have hm : e ∈ A ∪ B := by rw [hu]; exact Finset.mem_univ _
      exact (Finset.mem_union.mp hm).resolve_left he
    · intro he ha
      exact Finset.disjoint_left.mp hd ha he
  have hPc : (Finset.univ \ P).Nonempty := by
    obtain ⟨e, he⟩ := hneB
    exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => Finset.disjoint_left.mp hd (hPA
        hm) he⟩⟩
  have hlA := whitney_lambda_eq_one_of_two_contacts G hc A hneA (hBc.symm ▸ hneB) a b hab hbA
  have hlP := whitney_lambda_eq_one_of_two_contacts G hc P hp.1 hPc u v huv hbP
  have hg : (A : Set E) ⊆ G.graphicMatroid.E := by simp
  have hr := whitney_componentReferenceChange_iff G.graphicMatroid (A : Set E) (P : Set E) (Q :
      Set E) hg hP (hlP.trans hlA.symm)
  have hground : G.graphicMatroid.E = Set.univ := by simp
  have hBset : G.graphicMatroid.E \ (A : Set E) = (B : Set E) := by
    rw [hground, ← hBc]
    simp
  have hPset : G.graphicMatroid.E \ (P : Set E) = ((Finset.univ \ P : Finset E) : Set E) := by
    rw [hground]
    simp
  rw [hBset, hPset] at hr
  simpa only [Finset.coe_inj] using hr

end WhitneyGraphicReferenceChange
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyIntrinsicFamilyTransport
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F]
theorem whitney_generalizedBlockCycle_intrinsicFamily_transport
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B P : Finset E) (a b : V)
    (h : WhitneyGeneralizedBlockCycle G A B a b)
    (hP : IsMaximalConnectedRestriction (G.graphicMatroid ↾ (A : Set E)) (P : Set E)) :
    ∃ x y : W,
      WhitneyGeneralizedBlockCycle H (P.map f.toEmbedding) (Finset.univ \ P.map f.toEmbedding) x y ∧
      ∀ Q : Finset E,
        (IsMaximalConnectedRestriction (G.graphicMatroid ↾ (A : Set E)) (Q : Set E) ∨
          IsMaximalConnectedRestriction (G.graphicMatroid ↾ (B : Set E)) (Q : Set E)) ↔
        (IsMaximalConnectedRestriction (H.graphicMatroid ↾ (P.map f.toEmbedding : Set F)) (Q.map
            f.toEmbedding : Set F) ∨
          IsMaximalConnectedRestriction (H.graphicMatroid ↾ ((Finset.univ \ P.map f.toEmbedding :
              Finset F) : Set F)) (Q.map f.toEmbedding : Set F)) := by
  classical
  have hcopy := h
  obtain ⟨hu, hd, _, _, hA, hB⟩ := hcopy
  obtain ⟨hPA, hp, u, v, huv, hbP⟩ := whitney_blockChain_intrinsic_component G A a b hA P hP
  obtain ⟨hneB, _, _⟩ := whitney_blockChain_properties G B b a hB
  have hPc : (Finset.univ \ P).Nonempty := by
    obtain ⟨e, he⟩ := hneB
    exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => Finset.disjoint_left.mp hd (hPA
        hm) he⟩⟩
  obtain ⟨x, y, hH⟩ := whitney_generalizedBlockCycle_of_transported_piece G H f hm hc P hp hPc u v
      huv hbP
  refine ⟨x, y, hH, ?_⟩
  have hcomp : (Finset.univ \ P).map f.toEmbedding = Finset.univ \ P.map f.toEmbedding := by
    ext z
    constructor
    · intro hz
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hh
      obtain ⟨d, hd, hde⟩ := Finset.mem_map.mp hh
      exact (Finset.mem_sdiff.mp he).2 (f.injective hde ▸ hd)
    · intro hz
      refine Finset.mem_map.mpr ⟨f.symm z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩,
          f.apply_symm_apply z⟩
      intro hh
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_map.mpr ⟨f.symm z, hh, f.apply_symm_apply z⟩)
  intro Q
  have h1 := whitney_generalizedBlockCycle_referenceChange_iff G hc A B P Q a b h hP
  have h2 := whitney_restricted_maximalConnectedRestriction_map_iff G H f hm P Q
  have h3 := whitney_restricted_maximalConnectedRestriction_map_iff G H f hm (Finset.univ \ P) Q
  rw [hcomp] at h3
  have h4 : IsMaximalConnectedRestriction (G.graphicMatroid ↾ (P : Set E)) (Q : Set E) ↔ Q = P := by
    constructor
    · intro hQ
      have he := hQ.2.2.2 (P : Set E) hQ.2.1 (by simp)
        (by rw [Matroid.restrict_restrict_eq _ (Set.Subset.rfl)];
            exact ((G.isGraphicBlockCandidate_iff_restrict_connected P).mp hp).2)
      · exact Finset.coe_inj.mp he.symm
    · rintro rfl
      exact whitney_chain_leaf_maximality G Q hp
  rw [← h2, ← h3, h4]
  exact h1

end WhitneyIntrinsicFamilyTransport
end Theorie.Reseaux
namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyNontrivialPieceSeparation
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F]

omit [Fintype F] in
theorem whitney_hasEdgeSeparation_of_nontrivial_piece [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (P : Finset E) (hp : G.IsGraphicBlockCandidate P)
    (hP : 2 ≤ P.card) (hsmall : P.card + 1 < Fintype.card E)
    (a b : V) (hab : a ≠ b)
    (hb : G.edgePartBoundary (P : Set E) = ({a, b} : Set V)) :
    H.HasEdgeSeparation 2 := by
  classical
  let := Fintype.ofFinite F
  have hQ : 2 ≤ (Finset.univ \ P).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  have hn : (Finset.univ \ P).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨_, _, x, y, hxy, hboundary⟩ :=
    whitney_twoContact_piece_map G H f hm hc P hp hn a b hab hb
  let S := P.map f.toEmbedding
  have hs : 2 ≤ S.card := by simpa [S] using hP
  have ht : 2 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have he := Fintype.card_congr f
    have hcard : S.card = P.card := by simp [S]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ \ S).card by omega)
  refine ⟨(S : Set F), ⟨i, hi, j, hj, hij⟩, ?_, ?_⟩
  · exact ⟨k, (Finset.mem_sdiff.mp hk).2, l, (Finset.mem_sdiff.mp hl).2, hkl⟩
  · refine ⟨{x, y}, by simp [hxy], ?_⟩
    rw [show H.edgePartBoundary (S : Set F) = ({x, y} : Set W) from hboundary]
    simp

end WhitneyNontrivialPieceSeparation
end Theorie.Reseaux
