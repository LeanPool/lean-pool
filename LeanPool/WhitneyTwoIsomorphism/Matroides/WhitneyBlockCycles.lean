/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.WhitneyBlockDecomposition

/-!
# Generalized Whitney block cycles

Boundary contacts, block chains, generalized block cycles, intrinsic
connected restrictions, and structural alternatives for graphic matroids.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
section WhitneyGeneralizedCycleBoundary
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_partition_boundary_eq_inter
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B) :
    G.edgePartBoundary (A : Set E) =
      (incidentVerticesFinset G A : Set V) ∩
      (incidentVerticesFinset G B : Set V) := by
  classical
  have hc : (B : Set E) = (A : Set E)ᶜ := by
    ext e
    change e ∈ B ↔ e ∉ A
    constructor
    · intro hb ha
      exact Finset.disjoint_left.mp hd ha hb
    · intro ha
      have he : e ∈ A ∪ B := by rw [hu]; exact Finset.mem_univ e
      exact (Finset.mem_union.mp he).resolve_left ha
  ext v
  change v ∈ G.edgePartVertices (A : Set E) ∧
    v ∈ G.edgePartVertices (A : Set E)ᶜ ↔
    v ∈ incidentVerticesFinset G A ∧ v ∈ incidentVerticesFinset G B
  rw [← hc, mem_incidentVerticesFinset, mem_incidentVerticesFinset]
  rfl

end WhitneyGeneralizedCycleBoundary
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyGeneralizedCycleContacts
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_boundary_not_subset_singleton_of_connected [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Set E) (hS : S.Nonempty) (hT : Sᶜ.Nonempty) (b : V) :
    ¬ G.edgePartBoundary S ⊆ ({b} : Set V) := by
  classical
  let := Fintype.ofFinite E
  intro hb
  obtain ⟨e, he⟩ := hS
  obtain ⟨f, hf⟩ := hT
  have heg : e ∈ G.graphicMatroid.E := by simp
  have hfg : f ∈ G.graphicMatroid.E := by simp
  rcases hc ⟨e, heg⟩ ⟨f, hfg⟩ with h | ⟨C, hC, heC, hfC⟩
  · have hef : e = f := congrArg Subtype.val h
    exact hf (hef ▸ he)
  · rcases whitney_matroid_circuits_confined_of_separator G S b hb C hC with h | h
    · exact hf (h hfC)
    · exact (h heC) he

end WhitneyGeneralizedCycleContacts
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyExactTwoContacts
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_boundary_eq_pair_of_connected [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Set E) (hS : S.Nonempty) (hT : Sᶜ.Nonempty)
    (a b : V) (hb : G.edgePartBoundary S ⊆ ({a, b} : Set V)) :
    a ≠ b ∧ G.edgePartBoundary S = ({a, b} : Set V) := by
  classical
  let := Fintype.ofFinite E
  have hn := whitney_boundary_not_subset_singleton_of_connected G hc S hS hT
  have hab : a ≠ b := by
    intro h
    subst b
    exact hn a (by simpa using hb)
  have ha : a ∈ G.edgePartBoundary S := by
    by_contra h
    apply hn b
    intro v hv
    rcases Set.mem_insert_iff.mp (hb hv) with he | he
    · exact False.elim (h (he ▸ hv))
    · exact he
  have hbmem : b ∈ G.edgePartBoundary S := by
    by_contra h
    apply hn a
    intro v hv
    rcases Set.mem_insert_iff.mp (hb hv) with he | he
    · exact Set.mem_singleton_iff.mpr he
    · exact False.elim (h ((Set.mem_singleton_iff.mp he) ▸ hv))
  refine ⟨hab, Set.Subset.antisymm hb ?_⟩
  intro v hv
  rcases Set.mem_insert_iff.mp hv with he | he
  · exact he.symm ▸ ha
  · exact (Set.mem_singleton_iff.mp he).symm ▸ hbmem

end WhitneyExactTwoContacts
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyPieceContacts
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_partition_exact_contacts
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B : Finset E) (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (a b : V) (hb : G.edgePartBoundary (A : Set E) ⊆ ({a, b} : Set V)) :
    a ≠ b ∧
    (incidentVerticesFinset G A : Set V) ∩
      (incidentVerticesFinset G B : Set V) = ({a, b} : Set V) := by
  classical
  have hS : (A : Set E).Nonempty := by
    obtain ⟨e, he⟩ := hA
    exact ⟨e, he⟩
  have hT : (A : Set E)ᶜ.Nonempty := by
    obtain ⟨e, he⟩ := hB
    exact ⟨e, fun ha => Finset.disjoint_left.mp hd ha he⟩
  obtain ⟨hab, heq⟩ := whitney_boundary_eq_pair_of_connected G hc (A : Set E) hS hT a b hb
  exact ⟨hab, (whitney_partition_boundary_eq_inter G A B hu hd).symm.trans heq⟩

end WhitneyPieceContacts
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubpartitionBoundary
variable {V E : Type*}

theorem whitney_subpartition_boundary_subset
    (G : Network V E) (A B S : Set E) (hu : A ∪ B = S) :
    G.edgePartBoundary A ⊆
      (G.edgePartVertices A ∩ G.edgePartVertices B) ∪ G.edgePartBoundary S := by
  intro v hv
  rcases hv with ⟨⟨e, he, hev⟩, ⟨f, hf, hfv⟩⟩
  have heS : e ∈ S := by
    rw [← hu]
    exact Or.inl he
  by_cases hfS : f ∈ S
  · have hfB : f ∈ B := by
      rw [← hu] at hfS
      exact hfS.resolve_left hf
    exact Or.inl ⟨⟨e, he, hev⟩, ⟨f, hfB, hfv⟩⟩
  · exact Or.inr ⟨⟨e, heS, hev⟩, ⟨f, hfS, hfv⟩⟩

end WhitneySubpartitionBoundary
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyDisjointSubpartition
variable {V E : Type*}

theorem whitney_subpartition_boundary_subset_of_disjoint
    (G : Network V E) (A B S : Set E) (hu : A ∪ B = S)
    (hd : Disjoint (G.edgePartVertices A) (G.edgePartVertices B)) :
    G.edgePartBoundary A ⊆ G.edgePartBoundary S := by
  intro v hv
  rcases whitney_subpartition_boundary_subset G A B S hu hv with h | h
  · exact False.elim (Set.disjoint_left.mp hd h.1 h.2)
  · exact h

end WhitneyDisjointSubpartition
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyPieceIndecomposability
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_piece_not_disjoint_subpartition [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B S : Set E) (hu : A ∪ B = S)
    (hA : A.Nonempty) (hB : B.Nonempty) (hS : Sᶜ.Nonempty)
    (a b : V) (hb : G.edgePartBoundary S ⊆ ({a, b} : Set V)) :
    ¬ Disjoint (G.edgePartVertices A) (G.edgePartVertices B) := by
  let := Fintype.ofFinite E
  intro hd
  obtain ⟨e, he⟩ := hS
  have hAc : Aᶜ.Nonempty := ⟨e, fun h => he (hu ▸ Or.inl h)⟩
  have hBc : Bᶜ.Nonempty := ⟨e, fun h => he (hu ▸ Or.inr h)⟩
  have hAb := (whitney_subpartition_boundary_subset_of_disjoint G A B S hu hd).trans hb
  have hu_swap : B ∪ A = S := (Set.union_comm B A).trans hu
  have hBb := (whitney_subpartition_boundary_subset_of_disjoint G B A S hu_swap hd.symm).trans hb
  obtain ⟨_, hAe⟩ := whitney_boundary_eq_pair_of_connected G hc A hA hAc a b hAb
  obtain ⟨_, hBe⟩ := whitney_boundary_eq_pair_of_connected G hc B hB hBc a b hBb
  have haA : a ∈ G.edgePartBoundary A := by rw [hAe]; simp
  have haB : a ∈ G.edgePartBoundary B := by rw [hBe]; simp
  exact Set.disjoint_left.mp hd haA.1 haB.1

end WhitneyPieceIndecomposability
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPieceVertexImage
variable {V E : Type*} [Fintype V]

theorem whitney_incident_edgePartVertices_image
    (G : Network V E) (S : Finset E) (T : Set (↥S)) :
    Set.image Subtype.val ((G.incidentSubnetwork S).edgePartVertices T) =
      G.edgePartVertices (Set.image Subtype.val T) := by
  ext v
  constructor
  · rintro ⟨w, ⟨e, he, hw⟩, rfl⟩
    refine ⟨e.val, ⟨e, he, rfl⟩, ?_⟩
    rcases hw with ht | hh
    · exact Or.inl (congrArg Subtype.val ht)
    · exact Or.inr (congrArg Subtype.val hh)
  · rintro ⟨e, ⟨i, hi, rfl⟩, hv⟩
    rcases hv with ht | hh
    · refine ⟨(G.incidentSubnetwork S).tail i, ⟨i, hi, Or.inl rfl⟩, ?_⟩
      exact ht
    · refine ⟨(G.incidentSubnetwork S).head i, ⟨i, hi, Or.inr rfl⟩, ?_⟩
      exact hh

end WhitneyPieceVertexImage
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyPieceConnected
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_piece_connected [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Finset E) (hS : (S : Set E)ᶜ.Nonempty)
    (a b : V) (hb : G.edgePartBoundary (S : Set E) ⊆ ({a, b} : Set V)) :
    ∀ u v, (G.incidentSubnetwork S).Reaches u v := by
  classical
  let := Fintype.ofFinite E
  intro u v
  by_contra hn
  have hi : ∀ w, ∃ e, (G.incidentSubnetwork S).tail e = w ∨
      (G.incidentSubnetwork S).head e = w := by
    intro w
    obtain ⟨e, he, hw⟩ := (mem_incidentVerticesFinset G S w.val).mp w.property
    refine ⟨⟨e, he⟩, ?_⟩
    rcases hw with ht | hh
    · exact Or.inl (Subtype.ext ht)
    · exact Or.inr (Subtype.ext hh)
  obtain ⟨T, hT, hTc, hB⟩ := whitney_nontrivial_partition_of_disconnected (G.incidentSubnetwork S)
      hi u v hn
  let A : Set E := Set.image Subtype.val T
  let B : Set E := Set.image Subtype.val Tᶜ
  have hu : A ∪ B = (S : Set E) := by
    ext e
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact i.property
    · intro he
      by_cases ht : (⟨e, he⟩ : ↥S) ∈ T
      · exact Or.inl ⟨⟨e, he⟩, ht, rfl⟩
      · exact Or.inr ⟨⟨e, he⟩, ht, rfl⟩
  have hd : Disjoint (G.edgePartVertices A) (G.edgePartVertices B) := by
    dsimp [A, B]
    rw [← whitney_incident_edgePartVertices_image G S T,
        ← whitney_incident_edgePartVertices_image G S Tᶜ]
    apply Set.disjoint_left.mpr
    rintro w ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy : y = x := Subtype.ext he
    subst y
    have hm : x ∈ (G.incidentSubnetwork S).edgePartBoundary T := ⟨hx, hy⟩
    rw [hB] at hm
    exact hm
  exact whitney_piece_not_disjoint_subpartition G hc A B (S : Set E) hu (hT.image _) (hTc.image _)
      hS a b hb hd

end WhitneyPieceConnected
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyLocalizedSubpartitionBoundary
variable {V E : Type*}

theorem whitney_subpartition_boundary_localized
    (G : Network V E) (A B S : Set E) (hu : A ∪ B = S) :
    G.edgePartBoundary A ⊆
      (G.edgePartVertices A ∩ G.edgePartVertices B) ∪
      (G.edgePartVertices A ∩ G.edgePartBoundary S) := by
  intro v hv
  rcases whitney_subpartition_boundary_subset G A B S hu hv with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hv.1, h⟩

end WhitneyLocalizedSubpartitionBoundary
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneySubpieceContact
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_subpiece_has_external_contact [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B S : Set E) (hu : A ∪ B = S)
    (hA : A.Nonempty) (hS : Sᶜ.Nonempty)
    (c : V)
    (hi : G.edgePartVertices A ∩ G.edgePartVertices B ⊆ ({c} : Set V)) :
    ∃ v : V, v ∈ G.edgePartVertices A ∧ v ∈ G.edgePartBoundary S ∧ v ≠ c := by
  classical
  let := Fintype.ofFinite E
  by_contra hn
  obtain ⟨e, he⟩ := hS
  have hAc : Aᶜ.Nonempty := ⟨e, fun h => he (hu ▸ Or.inl h)⟩
  apply whitney_boundary_not_subset_singleton_of_connected G hc A hA hAc c
  intro v hv
  rcases whitney_subpartition_boundary_localized G A B S hu hv with h | h
  · exact hi h
  · apply Set.mem_singleton_iff.mpr
    by_contra hne
    exact hn ⟨v, h.1, h.2, hne⟩

end WhitneySubpieceContact
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneySubpieceContactDistribution
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_subpiece_contacts_distributed [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B S : Set E) (hu : A ∪ B = S)
    (hA : A.Nonempty) (hB : B.Nonempty) (hS : Sᶜ.Nonempty)
    (a b c : V) (hb : G.edgePartBoundary S = ({a, b} : Set V))
    (hi : G.edgePartVertices A ∩ G.edgePartVertices B ⊆ ({c} : Set V)) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((a ∈ G.edgePartVertices A ∧ b ∈ G.edgePartVertices B) ∨
       (b ∈ G.edgePartVertices A ∧ a ∈ G.edgePartVertices B)) := by
  let := Fintype.ofFinite E
  obtain ⟨x, hxA, hxS, hxc⟩ := whitney_subpiece_has_external_contact G hc A B S hu hA hS c hi
  have hiB : G.edgePartVertices B ∩ G.edgePartVertices A ⊆ ({c} : Set V) := by
    intro v hv
    exact hi ⟨hv.2, hv.1⟩
  have hu_swap : B ∪ A = S := (Set.union_comm B A).trans hu
  obtain ⟨y, hyB, hyS, hyc⟩ := whitney_subpiece_has_external_contact G hc B A S hu_swap hB hS c hiB
  have hxy : x ≠ y := by
    intro h
    subst y
    exact hxc (Set.mem_singleton_iff.mp (hi ⟨hxA, hyB⟩))
  rw [hb] at hxS hyS
  have hx : x = a ∨ x = b := by simpa using hxS
  have hy : y = a ∨ y = b := by simpa using hyS
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (hxy rfl)
  · exact ⟨hxy, hxc, hyc, Or.inl ⟨hxA, hyB⟩⟩
  · exact ⟨hxy.symm, hyc, hxc, Or.inr ⟨hxA, hyB⟩⟩
  · exact False.elim (hxy rfl)

end WhitneySubpieceContactDistribution
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneySubpieceExactBoundary
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_subpiece_boundary_eq_pair [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B S : Set E) (hu : A ∪ B = S)
    (hA : A.Nonempty) (hS : Sᶜ.Nonempty)
    (a b c : V) (hb : G.edgePartBoundary S = ({a, b} : Set V))
    (hi : G.edgePartVertices A ∩ G.edgePartVertices B ⊆ ({c} : Set V))
    (hbB : b ∈ G.edgePartVertices B) (hbc : b ≠ c) :
    a ≠ c ∧ G.edgePartBoundary A = ({a, c} : Set V) := by
  let := Fintype.ofFinite E
  obtain ⟨e, he⟩ := hS
  have hAc : Aᶜ.Nonempty := ⟨e, fun h => he (hu ▸ Or.inl h)⟩
  apply whitney_boundary_eq_pair_of_connected G hc A hA hAc a c
  intro v hv
  rcases whitney_subpartition_boundary_localized G A B S hu hv with h | h
  · exact Set.mem_insert_iff.mpr (Or.inr (hi h))
  · have hm := h.2
    rw [hb] at hm
    rcases Set.mem_insert_iff.mp hm with ha | hbv
    · exact Set.mem_insert_iff.mpr (Or.inl ha)
    · have hvb : v = b := Set.mem_singleton_iff.mp hbv
      subst v
      exact False.elim (hbc (Set.mem_singleton_iff.mp (hi ⟨h.1, hbB⟩)))

end WhitneySubpieceExactBoundary
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneySubpartitionExactBoundaries
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_subpartition_exact_boundaries [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B S : Set E) (hu : A ∪ B = S)
    (hA : A.Nonempty) (hB : B.Nonempty) (hS : Sᶜ.Nonempty)
    (a b c : V) (hb : G.edgePartBoundary S = ({a, b} : Set V))
    (hi : G.edgePartVertices A ∩ G.edgePartVertices B ⊆ ({c} : Set V)) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((G.edgePartBoundary A = ({a, c} : Set V) ∧
        G.edgePartBoundary B = ({b, c} : Set V)) ∨
       (G.edgePartBoundary A = ({b, c} : Set V) ∧
        G.edgePartBoundary B = ({a, c} : Set V))) := by
  let := Fintype.ofFinite E
  obtain ⟨hab, hac, hbc, hd⟩ := whitney_subpiece_contacts_distributed G hc A B S hu hA hB hS a b c
      hb hi
  have huB : B ∪ A = S := by rw [Set.union_comm]; exact hu
  have hiB : G.edgePartVertices B ∩ G.edgePartVertices A ⊆ ({c} : Set V) := by
    intro v hv
    exact hi ⟨hv.2, hv.1⟩
  have hbB : G.edgePartBoundary S = ({b, a} : Set V) := by
    rw [hb, Set.pair_comm]
  refine ⟨hab, hac, hbc, ?_⟩
  rcases hd with ⟨haA, hbBv⟩ | ⟨hbA, haB⟩
  · exact Or.inl ⟨(whitney_subpiece_boundary_eq_pair G hc A B S hu hA hS a b c hb hi hbBv hbc).2,
      (whitney_subpiece_boundary_eq_pair G hc B A S huB hB hS b a c hbB hiB haA hac).2⟩
  · exact Or.inr ⟨(whitney_subpiece_boundary_eq_pair G hc A B S hu hA hS b a c hbB hi haB hac).2,
      (whitney_subpiece_boundary_eq_pair G hc B A S huB hB hS a b c hb hiB hbA hbc).2⟩

end WhitneySubpartitionExactBoundaries
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneySubpartitionExactIntersection
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_subpartition_intersection_eq_singleton [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B S : Set E) (hu : A ∪ B = S)
    (hA : A.Nonempty) (hB : B.Nonempty) (hS : Sᶜ.Nonempty)
    (a b c : V) (hb : G.edgePartBoundary S ⊆ ({a, b} : Set V))
    (hi : G.edgePartVertices A ∩ G.edgePartVertices B ⊆ ({c} : Set V)) :
    G.edgePartVertices A ∩ G.edgePartVertices B = ({c} : Set V) := by
  classical
  let := Fintype.ofFinite E
  have hn := whitney_piece_not_disjoint_subpartition G hc A B S hu hA hB hS a b hb
  have hmem : c ∈ G.edgePartVertices A ∩ G.edgePartVertices B := by
    by_contra hm
    apply hn
    apply Set.disjoint_left.mpr
    intro v hvA hvB
    have hv : v = c := Set.mem_singleton_iff.mp (hi ⟨hvA, hvB⟩)
    subst v
    exact hm ⟨hvA, hvB⟩
  apply Set.Subset.antisymm hi
  intro v hv
  have he : v = c := Set.mem_singleton_iff.mp hv
  subst v
  exact hmem

end WhitneySubpartitionExactIntersection
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyIncidentIntersectionTransport
variable {V E : Type*} [Fintype V]

theorem whitney_incident_intersection_subset_singleton
    (G : Network V E) (S : Finset E)
    (T U : Set (↥S)) (c : ↥(incidentVerticesFinset G S))
    (h : (G.incidentSubnetwork S).edgePartVertices T ∩
      (G.incidentSubnetwork S).edgePartVertices U ⊆ ({c} : Set _)) :
    G.edgePartVertices (Set.image Subtype.val T) ∩
      G.edgePartVertices (Set.image Subtype.val U) ⊆ ({c.val} : Set V) := by
  rw [← whitney_incident_edgePartVertices_image G S T,
      ← whitney_incident_edgePartVertices_image G S U]
  intro v hv
  obtain ⟨x, hx, hxe⟩ := hv.1
  obtain ⟨y, hy, hye⟩ := hv.2
  have hxy : x = y := Subtype.ext (hxe.trans hye.symm)
  subst y
  have hxc : x = c := Set.mem_singleton_iff.mp (h ⟨hx, hy⟩)
  exact Set.mem_singleton_iff.mpr (hxe.symm.trans (congrArg Subtype.val hxc))

end WhitneyIncidentIntersectionTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyIncidentPartitionTransport
variable {V E : Type*} [Fintype V]

theorem whitney_incident_partition_intersection_subset
    (G : Network V E) (S : Finset E)
    (T : Set (↥S)) (c : ↥(incidentVerticesFinset G S))
    (h : (G.incidentSubnetwork S).edgePartBoundary T ⊆ ({c} : Set _)) :
    G.edgePartVertices (Set.image Subtype.val T) ∩
      G.edgePartVertices (Set.image Subtype.val Tᶜ) ⊆ ({c.val} : Set V) := by
  apply whitney_incident_intersection_subset_singleton G S T Tᶜ c
  exact h

end WhitneyIncidentPartitionTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyPieceSubdivision
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_piece_subdivision [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Finset E) (hS : S.Nonempty) (hSc : (S : Set E)ᶜ.Nonempty)
    (a b : V) (hb : G.edgePartBoundary (S : Set E) = ({a, b} : Set V))
    (hn : ¬ G.IsGraphicBlockCandidate S) :
    ∃ (A B : Finset E) (c : V),
      A.Nonempty ∧ B.Nonempty ∧ A ∪ B = S ∧ Disjoint A B ∧
      A.card < S.card ∧ B.card < S.card ∧
      a ≠ c ∧ b ≠ c ∧
      G.edgePartVertices (A : Set E) ∩ G.edgePartVertices (B : Set E) = ({c} : Set V) ∧
      G.edgePartBoundary (A : Set E) = ({a, c} : Set V) ∧
      G.edgePartBoundary (B : Set E) = ({b, c} : Set V) := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨T, c, hT, hTc, hBoundary⟩ := whitney_incident_partition_of_not_blockCandidate G S hS hn
  obtain ⟨A, B, hA, hB, hu, hd, hAl, hBl, hm⟩ := whitney_partition_finsets_card_lt S T hT hTc
  have hAS : A ⊆ S := by intro e he; rw [← hu]; exact Finset.mem_union.mpr (Or.inl he)
  have hBS : B ⊆ S := by intro e he; rw [← hu]; exact Finset.mem_union.mpr (Or.inr he)
  have hAi : Set.image Subtype.val T = (A : Set E) := by
    ext e
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hm i).1.mpr hi
    · intro he
      exact ⟨⟨e, hAS he⟩, (hm ⟨e, hAS he⟩).1.mp he, rfl⟩
  have hBi : Set.image Subtype.val Tᶜ = (B : Set E) := by
    ext e
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hm i).2.mpr hi
    · intro he
      exact ⟨⟨e, hBS he⟩, (hm ⟨e, hBS he⟩).2.mp he, rfl⟩
  have hi := whitney_incident_partition_intersection_subset G S T c hBoundary
  rw [hAi, hBi] at hi
  have huSet : (A : Set E) ∪ (B : Set E) = (S : Set E) := by
    rw [← Finset.coe_union, hu]
  have hAn : (A : Set E).Nonempty := by simpa using hA
  have hBn : (B : Set E).Nonempty := by simpa using hB
  have hInt := whitney_subpartition_intersection_eq_singleton G hc _ _ _ huSet hAn hBn hSc a b
      c.val hb.le hi
  obtain ⟨_, hac, hbc, hcases⟩ := whitney_subpartition_exact_boundaries G hc _ _ _ huSet hAn hBn
      hSc a b c.val hb hi
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨A, B, c.val, hA, hB, hu, hd, hAl, hBl, hac, hbc, hInt, ha, hb⟩
  · exact ⟨B, A, c.val, hB, hA, by rw [Finset.union_comm]; exact hu, hd.symm, hBl, hAl, hac, hbc,
      by rw [Set.inter_comm]; exact hInt, hb, ha⟩

end WhitneyPieceSubdivision
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyBlockChainDefinition
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- A sequence of network blocks joined through specified contact vertices. -/
inductive WhitneyBlockChain (G : Network V E) : Finset E → V → V → Prop where
  | leaf (S : Finset E) (a b : V)
      (hne : a ≠ b)
      (hblock : G.IsGraphicBlockCandidate S)
      (hboundary : G.edgePartBoundary (S : Set E) = ({a, b} : Set V)) :
      WhitneyBlockChain G S a b
  | join (S A B : Finset E) (a b c : V)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hu : A ∪ B = S) (hd : Disjoint A B)
      (hAl : A.card < S.card) (hBl : B.card < S.card)
      (hi : G.edgePartVertices (A : Set E) ∩ G.edgePartVertices (B : Set E) = ({c} : Set V))
      (hb : G.edgePartBoundary (S : Set E) = ({a, b} : Set V))
      (hleft : WhitneyBlockChain G A a c)
      (hright : WhitneyBlockChain G B c b) :
      WhitneyBlockChain G S a b

end WhitneyBlockChainDefinition
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyBlockChainExistence
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_blockChain_exists [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Finset E) (hS : S.Nonempty) (hSc : (S : Set E)ᶜ.Nonempty)
    (a b : V) (hb : G.edgePartBoundary (S : Set E) = ({a, b} : Set V)) :
    WhitneyBlockChain G S a b := by
  classical
  let := Fintype.ofFinite E
  induction hn : S.card using Nat.strong_induction_on generalizing S a b with
  | ind n ih =>
    have hab := (whitney_boundary_eq_pair_of_connected G hc (S : Set E) (by simpa using hS) hSc a
        b hb.le).1
    by_cases hblock : G.IsGraphicBlockCandidate S
    · exact WhitneyBlockChain.leaf S a b hab hblock hb
    · obtain ⟨A, B, c, hA, hB, hu, hd, hAl, hBl, hac, hbc, hi, ha, hbB⟩ :=
        whitney_piece_subdivision G hc S hS hSc a b hb hblock
      obtain ⟨e, he⟩ := hSc
      have hAc : (A : Set E)ᶜ.Nonempty := by
        refine ⟨e, ?_⟩
        intro hm
        apply he
        rw [← hu]
        exact Finset.mem_union.mpr (Or.inl hm)
      have hBc : (B : Set E)ᶜ.Nonempty := by
        refine ⟨e, ?_⟩
        intro hm
        apply he
        rw [← hu]
        exact Finset.mem_union.mpr (Or.inr hm)
      have hbBrev : G.edgePartBoundary (B : Set E) = ({c, b} : Set V) := by
        rw [hbB, Set.pair_comm]
      exact WhitneyBlockChain.join S A B a b c hab hac hbc hu hd hAl hBl hi hb
        (ih A.card (hn ▸ hAl) A hA hAc a c ha rfl)
        (ih B.card (hn ▸ hBl) B hB hBc c b hbBrev rfl)

end WhitneyBlockChainExistence
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyBlockChainProperties
variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem whitney_blockChain_properties
    (G : Network V E) (S : Finset E) (a b : V)
    (h : WhitneyBlockChain G S a b) :
    S.Nonempty ∧ a ≠ b ∧
      G.edgePartBoundary (S : Set E) = ({a, b} : Set V) := by
  induction h with
  | leaf S a b hne hblock hb =>
    exact ⟨hblock.1, hne, hb⟩
  | join S A B a b c hab hac hbc hu hd hAl hBl hi hb hl hr ihl ihr =>
    obtain ⟨e, he⟩ := ihl.1
    refine ⟨⟨e, ?_⟩, hab, hb⟩
    rw [← hu]
    exact Finset.mem_union.mpr (Or.inl he)

end WhitneyBlockChainProperties
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyGeneralizedBlockCycleDefinition
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Two block chains on complementary edge sets meeting exactly at their two contacts. -/
def WhitneyGeneralizedBlockCycle (G : Network V E) (A B : Finset E) (a b : V) : Prop :=
  A ∪ B = Finset.univ ∧ Disjoint A B ∧ a ≠ b ∧
  G.edgePartVertices (A : Set E) ∩ G.edgePartVertices (B : Set E) = ({a, b} : Set V) ∧
  WhitneyBlockChain G A a b ∧ WhitneyBlockChain G B b a

end WhitneyGeneralizedBlockCycleDefinition
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyGeneralizedBlockCycleExistence
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_generalizedBlockCycle_exists
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B : Finset E) (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (a b : V)
    (hb : G.edgePartBoundary (A : Set E) ⊆ ({a, b} : Set V)) :
    WhitneyGeneralizedBlockCycle G A B a b := by
  classical
  have hcomp : (A : Set E)ᶜ = (B : Set E) := by
    ext e
    change e ∉ A ↔ e ∈ B
    constructor
    · intro he
      have hm : e ∈ A ∪ B := by rw [hu]; exact Finset.mem_univ e
      exact (Finset.mem_union.mp hm).resolve_left he
    · intro he ha
      exact Finset.disjoint_left.mp hd ha he
  have hAn : (A : Set E).Nonempty := by simpa using hA
  have hBn : (B : Set E).Nonempty := by simpa using hB
  have hAc : (A : Set E)ᶜ.Nonempty := by rw [hcomp]; exact hBn
  have hBc : (B : Set E)ᶜ.Nonempty := by rw [← hcomp, compl_compl]; exact hAn
  obtain ⟨hab, hba⟩ := whitney_boundary_eq_pair_of_connected G hc (A : Set E) hAn hAc a b hb
  have hbb : G.edgePartBoundary (B : Set E) = ({b, a} : Set V) := by
    rw [← hcomp, G.edgePartBoundary_compl, hba, Set.pair_comm]
  have hi : G.edgePartVertices (A : Set E) ∩ G.edgePartVertices (B : Set E) = ({a, b} : Set V) := by
    rw [← hcomp]
    exact hba
  exact ⟨hu, hd, hab, hi,
    whitney_blockChain_exists G hc A hA hAc a b hba,
    whitney_blockChain_exists G hc B hB hBc b a hbb⟩

end WhitneyGeneralizedBlockCycleExistence
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyEdgeSeparationContacts
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_edgeSeparation_exact_contacts [Finite E]
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (X : Set E) (hs : G.IsEdgeSeparation X 2) :
    ∃ a b : V, a ≠ b ∧ G.edgePartBoundary X = ({a, b} : Set V) := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨⟨e, he, f, hf, hef⟩, ⟨g, hg, k, hk, hgk⟩, S, hS, hB⟩ := hs
  have hX : X.Nonempty := ⟨e, he⟩
  have hXc : Xᶜ.Nonempty := ⟨g, hg⟩
  have hne : (G.edgePartBoundary X).Nonempty := by
    by_contra hn
    apply whitney_boundary_not_subset_singleton_of_connected G hc X hX hXc (G.tail e)
    intro v hv
    exact False.elim (hn ⟨v, hv⟩)
  obtain ⟨a, ha⟩ := hne
  have haS : a ∈ S := hB ha
  have hn := whitney_boundary_not_subset_singleton_of_connected G hc X hX hXc a
  have hex : ∃ b ∈ G.edgePartBoundary X, b ≠ a := by
    by_contra hh
    apply hn
    intro v hv
    apply Set.mem_singleton_iff.mpr
    by_contra hva
    exact hh ⟨v, hv, hva⟩
  obtain ⟨b, hb, hba⟩ := hex
  have hbS : b ∈ S := hB hb
  have hab : a ≠ b := Ne.symm hba
  have hp : ({a, b} : Finset V) ⊆ S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact haS
    · exact hbS
  have hcard : ({a, b} : Finset V).card = 2 := by simp [hab]
  have heq : ({a, b} : Finset V) = S := by
    apply Finset.eq_of_subset_of_card_le hp
    rw [hcard]
    exact hS
  have hsub : G.edgePartBoundary X ⊆ ({a, b} : Set V) := by
    rw [← heq] at hB
    simpa using hB
  exact ⟨a, b, whitney_boundary_eq_pair_of_connected G hc X hX hXc a b hsub⟩

end WhitneyEdgeSeparationContacts
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyCycleOfEdgeSeparation
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_generalizedBlockCycle_of_edgeSeparation
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (X : Set E) (hs : G.IsEdgeSeparation X 2) :
    ∃ (A B : Finset E) (a b : V),
      (A : Set E) = X ∧ (B : Set E) = Xᶜ ∧
      WhitneyGeneralizedBlockCycle G A B a b := by
  classical
  obtain ⟨a, b, hab, hb⟩ := whitney_edgeSeparation_exact_contacts G hc X hs
  let A := Finset.univ.filter (fun e : E => e ∈ X)
  let B := Finset.univ.filter (fun e : E => e ∉ X)
  have hAX : (A : Set E) = X := by ext e; simp [A]
  have hBX : (B : Set E) = Xᶜ := by ext e; simp [B]
  have hu : A ∪ B = Finset.univ := by
    ext e
    simpa [A, B] using (em (e ∈ X))
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    have hx : e ∈ X := by simpa [A] using he
    have hnx : e ∉ X := by simpa [B] using hf
    exact hnx hx
  obtain ⟨⟨e, he, f, hf, hef⟩, ⟨g, hg, k, hk, hgk⟩, _⟩ := hs
  have hA : A.Nonempty := ⟨e, by simpa [A] using he⟩
  have hB : B.Nonempty := ⟨g, by simpa [B] using hg⟩
  have hBoundary : G.edgePartBoundary (A : Set E) ⊆ ({a, b} : Set V) := by
    rw [hAX, hb]
  exact ⟨A, B, a, b, hAX, hBX,
    whitney_generalizedBlockCycle_exists G hc A B hu hd hA hB a b hBoundary⟩

end WhitneyCycleOfEdgeSeparation
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyBlockChainCoverage
variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem whitney_blockChain_covers
    (G : Network V E) (S : Finset E) (a b : V)
    (h : WhitneyBlockChain G S a b) :
    ∀ e ∈ S, ∃ (P : Finset E) (u v : V),
      e ∈ P ∧ P ⊆ S ∧ u ≠ v ∧
      G.IsGraphicBlockCandidate P ∧
      G.edgePartBoundary (P : Set E) = ({u, v} : Set V) := by
  induction h with
  | leaf S a b hne hblock hb =>
    intro e he
    exact ⟨S, a, b, he, Finset.Subset.rfl, hne, hblock, hb⟩
  | join S A B a b c hab hac hbc hu hd hAl hBl hi hb hl hr ihl ihr =>
    intro e he
    rw [← hu] at he
    rcases Finset.mem_union.mp he with heA | heB
    · obtain ⟨P, u, v, heP, hPA, huv, hp, hboundary⟩ := ihl e heA
      refine ⟨P, u, v, heP, ?_, huv, hp, hboundary⟩
      intro x hx
      rw [← hu]
      exact Finset.mem_union.mpr (Or.inl (hPA hx))
    · obtain ⟨P, u, v, heP, hPB, huv, hp, hboundary⟩ := ihr e heB
      refine ⟨P, u, v, heP, ?_, huv, hp, hboundary⟩
      intro x hx
      rw [← hu]
      exact Finset.mem_union.mpr (Or.inr (hPB hx))

end WhitneyBlockChainCoverage
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyChainLocalBoundary
variable {V E : Type*} [Fintype V]

theorem whitney_incident_boundary_subset_of_intersection
    (G : Network V E) (S : Finset E) (T : Set (↥S))
    (c : ↥(incidentVerticesFinset G S))
    (h : G.edgePartVertices (Set.image Subtype.val T) ∩
      G.edgePartVertices (Set.image Subtype.val Tᶜ) ⊆ ({c.val} : Set V)) :
    (G.incidentSubnetwork S).edgePartBoundary T ⊆ ({c} : Set _) := by
  intro v hv
  change v ∈ (G.incidentSubnetwork S).edgePartVertices T ∩
    (G.incidentSubnetwork S).edgePartVertices Tᶜ at hv
  have hleft : v.val ∈ G.edgePartVertices (Set.image Subtype.val T) := by
    rw [← whitney_incident_edgePartVertices_image G S T]
    exact ⟨v, hv.1, rfl⟩
  have hright : v.val ∈ G.edgePartVertices (Set.image Subtype.val Tᶜ) := by
    rw [← whitney_incident_edgePartVertices_image G S Tᶜ]
    exact ⟨v, hv.2, rfl⟩
  apply Set.mem_singleton_iff.mpr
  apply Subtype.ext
  exact Set.mem_singleton_iff.mp (h ⟨hleft, hright⟩)

end WhitneyChainLocalBoundary
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyChainPartitionImages
variable {E : Type*} [DecidableEq E]

theorem whitney_chain_partition_images
    (S A B : Finset E) (hu : A ∪ B = S) (hd : Disjoint A B) :
    let T : Set (↥S) := {e | e.val ∈ A}
    Set.image Subtype.val T = (A : Set E) ∧
      Set.image Subtype.val Tᶜ = (B : Set E) := by
  classical
  dsimp
  constructor
  · ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro he
      have heS : e ∈ S := by
        rw [← hu]
        exact Finset.mem_union.mpr (Or.inl he)
      exact ⟨⟨e, heS⟩, he, rfl⟩
  · ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hm := x.property
      have hmU : x.val ∈ A ∪ B := hu.symm ▸ hm
      exact (Finset.mem_union.mp hmU).resolve_left hx
    · intro he
      have heS : e ∈ S := by
        rw [← hu]
        exact Finset.mem_union.mpr (Or.inr he)
      refine ⟨⟨e, heS⟩, ?_, rfl⟩
      intro ha
      exact Finset.disjoint_left.mp hd ha he

end WhitneyChainPartitionImages
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyChainCircuitConfinement
variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem whitney_chain_partition_circuit_confinement
    (G : Network V E) (S A B : Finset E)
    (hu : A ∪ B = S) (hd : Disjoint A B) (c : V)
    (hi : G.edgePartVertices (A : Set E) ∩
      G.edgePartVertices (B : Set E) = ({c} : Set V))
    (C : Set (↥S)) (hC : (G.incidentSubnetwork S).graphicMatroid.IsCircuit C) :
    Set.image Subtype.val C ⊆ (A : Set E) ∨
      Set.image Subtype.val C ⊆ (B : Set E) := by
  classical
  let T : Set (↥S) := {e | e.val ∈ A}
  obtain ⟨hTA, hTB⟩ := whitney_chain_partition_images S A B hu hd
  have hc : c ∈ G.edgePartVertices (A : Set E) ∩ G.edgePartVertices (B : Set E) := by
    rw [hi]
    simp
  obtain ⟨e, he, hev⟩ := hc.1
  have heS : e ∈ S := by
    rw [← hu]
    exact Finset.mem_union.mpr (Or.inl he)
  have hcS : c ∈ incidentVerticesFinset G S :=
    (mem_incidentVerticesFinset G S c).mpr ⟨e, heS, hev⟩
  let d : ↥(incidentVerticesFinset G S) := ⟨c, hcS⟩
  have hb : (G.incidentSubnetwork S).edgePartBoundary T ⊆ ({d} : Set _) := by
    apply whitney_incident_boundary_subset_of_intersection G S T d
    change G.edgePartVertices (Set.image Subtype.val T) ∩
      G.edgePartVertices (Set.image Subtype.val Tᶜ) ⊆ ({c} : Set V)
    rw [hTA, hTB, hi]
  rcases whitney_matroid_circuits_confined_of_separator
    (G.incidentSubnetwork S) T d hb C hC with hL | hR
  · left
    rw [← hTA]
    exact Set.image_mono hL
  · right
    rw [← hTB]
    exact Set.image_mono hR

end WhitneyChainCircuitConfinement
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matroid
section WhitneyChainRestrictedConfinement
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_chain_restrict_circuit_confinement [Finite E]
    (G : Network V E) (S A B : Finset E)
    (hu : A ∪ B = S) (hd : Disjoint A B) (c : V)
    (hi : G.edgePartVertices (A : Set E) ∩
      G.edgePartVertices (B : Set E) = ({c} : Set V))
    (C : Set E) (hC : (G.graphicMatroid ↾ (S : Set E)).IsCircuit C) :
    C ⊆ (A : Set E) ∨ C ⊆ (B : Set E) := by
  classical
  let := Fintype.ofFinite E
  have hCS : C ⊆ (S : Set E) := by
    simpa using hC.subset_ground
  let D : Set (↥S) := {e | e.val ∈ C}
  have hD : Set.image Subtype.val D = C := by
    ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro he
      exact ⟨⟨e, hCS he⟩, he, rfl⟩
  have hglobal : G.graphicMatroid.IsCircuit C := by
    have hS : (S : Set E) ⊆ G.graphicMatroid.E := by
      rw [G.graphicMatroid_ground]
      exact Set.subset_univ _
    exact ((Matroid.restrict_isCircuit_iff hS).mp hC).1
  have hlocal : (G.incidentSubnetwork S).graphicMatroid.IsCircuit D := by
    apply (whitney_incidentSubnetwork_circuit_iff G S D).mpr
    rw [hD]
    exact hglobal
  simpa only [hD] using
    whitney_chain_partition_circuit_confinement G S A B hu hd c hi D hlocal

end WhitneyChainRestrictedConfinement
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matroid
open Theorie.Matroides
section WhitneyChainMaximality
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_chain_partition_maximality [Finite E]
    (G : Network V E) (S A B : Finset E)
    (hu : A ∪ B = S) (hd : Disjoint A B) (c : V)
    (hi : G.edgePartVertices (A : Set E) ∩
      G.edgePartVertices (B : Set E) = ({c} : Set V))
    (P : Set E) (hP : P ⊆ (A : Set E)) :
    IsMaximalConnectedRestriction (G.graphicMatroid ↾ (A : Set E)) P ↔
      IsMaximalConnectedRestriction (G.graphicMatroid ↾ (S : Set E)) P := by
  classical
  let := Fintype.ofFinite E
  have hAS : (A : Set E) ⊆ (S : Set E) := by
    intro e he
    change e ∈ S
    rw [← hu]
    exact Finset.mem_union.mpr (Or.inl he)
  have hg : (A : Set E) ⊆ (G.graphicMatroid ↾ (S : Set E)).E := by
    simpa using hAS
  have hc : ∀ C : Set E, (G.graphicMatroid ↾ (S : Set E)).IsCircuit C →
      C ⊆ (A : Set E) ∨ C ⊆ (A : Set E)ᶜ := by
    intro C hC
    rcases whitney_chain_restrict_circuit_confinement G S A B hu hd c hi C hC with hL | hR
    · exact Or.inl hL
    · right
      intro e he ha
      exact Finset.disjoint_left.mp hd ha (hR he)
  have h := whitney_maximalConnectedRestriction_restrict_iff
    (G.graphicMatroid ↾ (S : Set E)) (A : Set E) P hg hP hc
  rw [Matroid.restrict_restrict_eq _ hAS] at h
  exact h

end WhitneyChainMaximality
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matroid
open Theorie.Matroides
section WhitneyChainLeafMaximality
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_chain_leaf_maximality [Finite E]
    (G : Network V E) (S : Finset E)
    (hS : G.IsGraphicBlockCandidate S) :
    IsMaximalConnectedRestriction (G.graphicMatroid ↾ (S : Set E)) (S : Set E) := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨hne, hc⟩ := (G.isGraphicBlockCandidate_iff_restrict_connected S).mp hS
  refine ⟨by simpa using hne, by simp, ?_, ?_⟩
  · rw [Matroid.restrict_restrict_eq _ (Set.Subset.rfl)]
    exact hc
  · intro T hST hTS _
    apply Set.Subset.antisymm
    · simpa using hTS
    · exact hST

end WhitneyChainLeafMaximality
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matroid
open Theorie.Matroides
section WhitneyChainIntrinsicCoverage
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_blockChain_intrinsic_coverage [Finite E]
    (G : Network V E) (S : Finset E) (a b : V)
    (h : WhitneyBlockChain G S a b) :
    ∀ e ∈ S, ∃ (P : Finset E) (u v : V),
      e ∈ P ∧ P ⊆ S ∧ u ≠ v ∧
      G.IsGraphicBlockCandidate P ∧
      G.edgePartBoundary (P : Set E) = ({u, v} : Set V) ∧
      IsMaximalConnectedRestriction (G.graphicMatroid ↾ (S : Set E)) (P : Set E) := by
  let := Fintype.ofFinite E
  induction h with
  | leaf S a b hne hblock hb =>
    intro e he
    exact ⟨S, a, b, he, Finset.Subset.rfl, hne, hblock, hb,
      whitney_chain_leaf_maximality G S hblock⟩
  | join S A B a b c hab hac hbc hu hd hAl hBl hi hb hl hr ihl ihr =>
    intro e he
    rw [← hu] at he
    rcases Finset.mem_union.mp he with heA | heB
    · obtain ⟨P, u, v, heP, hPA, huv, hp, hboundary, hm⟩ := ihl e heA
      refine ⟨P, u, v, heP, ?_, huv, hp, hboundary, ?_⟩
      · intro x hx
        rw [← hu]
        exact Finset.mem_union.mpr (Or.inl (hPA hx))
      · exact (whitney_chain_partition_maximality G S A B hu hd c hi
          (P : Set E) (fun x hx => hPA hx)).mp hm
    · obtain ⟨P, u, v, heP, hPB, huv, hp, hboundary, hm⟩ := ihr e heB
      refine ⟨P, u, v, heP, ?_, huv, hp, hboundary, ?_⟩
      · intro x hx
        rw [← hu]
        exact Finset.mem_union.mpr (Or.inr (hPB hx))
      · have huBA : B ∪ A = S := by rw [Finset.union_comm, hu]
        have hiBA : G.edgePartVertices (B : Set E) ∩
            G.edgePartVertices (A : Set E) = ({c} : Set V) := by
          rw [Set.inter_comm, hi]
        exact (whitney_chain_partition_maximality G S B A huBA hd.symm c hiBA
          (P : Set E) (fun x hx => hPB hx)).mp hm

end WhitneyChainIntrinsicCoverage
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matroid
open Theorie.Matroides
section WhitneyChainIntrinsicComponents
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_blockChain_intrinsic_component [Finite E]
    (G : Network V E) (S : Finset E) (a b : V)
    (h : WhitneyBlockChain G S a b) (P : Finset E)
    (hm : IsMaximalConnectedRestriction
      (G.graphicMatroid ↾ (S : Set E)) (P : Set E)) :
    P ⊆ S ∧ G.IsGraphicBlockCandidate P ∧
      ∃ u v : V, u ≠ v ∧
        G.edgePartBoundary (P : Set E) = ({u, v} : Set V) := by
  classical
  let := Fintype.ofFinite E
  have hPS : P ⊆ S := by
    intro e he
    have hg := hm.2.1 (show e ∈ (P : Set E) from he)
    simpa using hg
  obtain ⟨e, he⟩ := hm.1
  obtain ⟨Q, u, v, heQ, hQS, huv, hblock, hb, hQ⟩ :=
    whitney_blockChain_intrinsic_coverage G S a b h e (hPS he)
  let M := G.graphicMatroid ↾ (S : Set E)
  obtain ⟨x, hx⟩ := (isMaximalConnectedRestriction_iff_componentSupport M (P : Set E)).mp hm
  obtain ⟨y, hy⟩ := (isMaximalConnectedRestriction_iff_componentSupport M (Q : Set E)).mp hQ
  let z : M.E := ⟨e, by simpa [M] using hPS he⟩
  have hxz : SameMatroidComponent M x z :=
    (mem_matroidComponentSupport_iff M x z).mp (hx ▸ he)
  have hyz : SameMatroidComponent M y z :=
    (mem_matroidComponentSupport_iff M y z).mp (hy ▸ heQ)
  have hxy : matroidComponentSupport M x = matroidComponentSupport M y := by
    unfold matroidComponentSupport
    rcases matroidComponent_eq_or_disjoint M x y with hEq | hDisj
    · rw [hEq]
    · exfalso
      exact Set.disjoint_left.mp hDisj hxz hyz
  have hPQ : P = Q := by
    ext t
    change t ∈ (P : Set E) ↔ t ∈ (Q : Set E)
    rw [hx, hy, hxy]
  subst Q
  exact ⟨hPS, hblock, u, v, huv, hb⟩

end WhitneyChainIntrinsicComponents
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyChainCardinality
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem whitney_partition_augmented_card_lt
    (A B P : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hB : 2 ≤ B.card) (hP : P ⊆ A) :
    P.card + 1 < Fintype.card E := by
  have hsum : A.card + B.card = Fintype.card E := by
    calc
      A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hd).symm
      _ = Fintype.card E := by rw [hu, Finset.card_univ]
  have hp := Finset.card_le_card hP
  omega

end WhitneyChainCardinality
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matroid
open Theorie.Matroides
section WhitneyCycleIntrinsicPieces
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_generalizedBlockCycle_intrinsic_pieces
    (G : Network V E) (A B : Finset E) (a b : V)
    (h : WhitneyGeneralizedBlockCycle G A B a b)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (P : Finset E)
    (hm : IsMaximalConnectedRestriction (G.graphicMatroid ↾ (A : Set E)) (P : Set E) ∨
      IsMaximalConnectedRestriction (G.graphicMatroid ↾ (B : Set E)) (P : Set E)) :
    G.IsGraphicBlockCandidate P ∧ P.card + 1 < Fintype.card E ∧
      ∃ u v : V, u ≠ v ∧
        G.edgePartBoundary (P : Set E) = ({u, v} : Set V) := by
  obtain ⟨hu, hd, hab, hi, hl, hr⟩ := h
  rcases hm with hm | hm
  · obtain ⟨hPA, hp, u, v, huv, hb⟩ :=
      whitney_blockChain_intrinsic_component G A a b hl P hm
    exact ⟨hp, whitney_partition_augmented_card_lt A B P hu hd hB hPA,
      u, v, huv, hb⟩
  · obtain ⟨hPB, hp, u, v, huv, hb⟩ :=
      whitney_blockChain_intrinsic_component G B b a hr P hm
    have huBA : B ∪ A = Finset.univ := by rw [Finset.union_comm, hu]
    exact ⟨hp, whitney_partition_augmented_card_lt B A P huBA hd.symm hA hPB,
      u, v, huv, hb⟩

end WhitneyCycleIntrinsicPieces
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyConnectedIncidence
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_two_incident_edges_of_connected [Finite E]
    (G : Network V E)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (hn : ∃ a b : E, a ≠ b)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v) :
    ∀ v : V, ∃ e f : E, e ≠ f ∧
      (G.tail e = v ∨ G.head e = v) ∧
      (G.tail f = v ∨ G.head f = v) := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨hl, hb⟩ := G.loopless_bridgeless_of_graphicMatroid_connected hc hn
  intro v
  obtain ⟨e, he⟩ := hi v
  by_contra h
  have hnone : ∀ f : ↥(Finset.univ.erase e),
      (G.restrictEdges (Finset.univ.erase e)).tail f ≠ v ∧
      (G.restrictEdges (Finset.univ.erase e)).head f ≠ v := by
    intro f
    have hfe : f.val ≠ e := (Finset.mem_erase.mp f.property).1
    constructor
    · intro hf
      exact h ⟨e, f.val, Ne.symm hfe, he, Or.inl hf⟩
    · intro hf
      exact h ⟨e, f.val, Ne.symm hfe, he, Or.inr hf⟩
  rcases he with ht | hh
  · have hr := hb e
    rw [ht] at hr
    exact hl e (ht.trans (network_reaches_eq_of_no_incident _ v hnone hr).symm)
  · have hr := (G.restrictEdges (Finset.univ.erase e)).reaches_reverse_path (hb e)
    rw [hh] at hr
    exact hl e ((network_reaches_eq_of_no_incident _ v hnone hr).trans hh.symm)

end WhitneyConnectedIncidence
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyConnectedSeparationAlternative
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_threeConnected_or_edgeSeparation [Finite E]
    (G : Network V E)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (hn : ∃ a b : E, a ≠ b)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hV : 3 < Nat.card V) :
    (∃ hl : ∀ e : E, G.tail e ≠ G.head e,
      IsVertexConnected (G.simpleSupport hl) 3) ∨ G.HasEdgeSeparation 2 := by
  classical
  let := Fintype.ofFinite E
  by_cases hs : G.HasEdgeSeparation 2
  · exact Or.inr hs
  · have hl := (G.loopless_bridgeless_of_graphicMatroid_connected hc hn).1
    exact Or.inl ⟨hl, G.three_connected_of_no_edgeSeparation hl hV
      (whitney_two_incident_edges_of_connected G hc hn hi) hs⟩

end WhitneyConnectedSeparationAlternative
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySmallParallel
variable {V E : Type*} [Fintype V] [Fintype E]

theorem whitney_parallel_of_small_vertices
    (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hV : Fintype.card V ≤ 3)
    (hE : 4 ≤ Fintype.card E) :
    ∃ e f : E, e ≠ f ∧ G.edgePair e = G.edgePair f := by
  classical
  by_contra hn
  have hi : Function.Injective G.edgePair := by
    intro e f hef
    by_contra hne
    exact hn ⟨e, f, hne, hef⟩
  let p : E → {a : Sym2 V // ¬ a.IsDiag} := fun e =>
    ⟨G.edgePair e, fun hd => hl e (Sym2.mk_isDiag_iff.mp hd)⟩
  have hp : Function.Injective p := by
    intro e f hef
    exact hi (congrArg Subtype.val hef)
  have hc := Fintype.card_le_of_injective p hp
  rw [Sym2.card_subtype_not_diag] at hc
  have hchoose : (Fintype.card V).choose 2 ≤ 3 := by
    interval_cases h : Fintype.card V <;> decide
  omega

end WhitneySmallParallel
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyParallelSeparation
variable {V E : Type*} [Fintype E]

theorem whitney_edgeSeparation_of_parallel
    (G : Network V E) (hE : 4 ≤ Fintype.card E)
    (e f : E) (hef : e ≠ f) (hp : G.edgePair e = G.edgePair f) :
    G.HasEdgeSeparation 2 := by
  classical
  let S : Finset E := (Finset.univ.erase e).erase f
  have hf : f ∈ Finset.univ.erase e := by simp [Ne.symm hef]
  have he : e ∈ (Finset.univ : Finset E) := Finset.mem_univ e
  have hs : S.card = Fintype.card E - 2 := by
    simp only [S, Finset.card_erase_of_mem hf, Finset.card_erase_of_mem he, Finset.card_univ]
    omega
  have hcard : 1 < S.card := by omega
  obtain ⟨g, hg, h, hh, hgh⟩ := Finset.one_lt_card.mp hcard
  have hg1 := Finset.mem_erase.mp hg
  have hh1 := Finset.mem_erase.mp hh
  exact G.hasEdgeSeparation_of_parallel hef hgh
    ⟨(Finset.mem_erase.mp hg1.2).1, hg1.1⟩
    ⟨(Finset.mem_erase.mp hh1.2).1, hh1.1⟩ hp

end WhitneyParallelSeparation
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyGeneralSeparationAlternative
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_threeConnected_or_edgeSeparation_of_card
    (G : Network V E)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hE : 4 ≤ Fintype.card E) :
    (∃ hl : ∀ e : E, G.tail e ≠ G.head e,
      IsVertexConnected (G.simpleSupport hl) 3) ∨ G.HasEdgeSeparation 2 := by
  classical
  have hn : ∃ a b : E, a ≠ b := by
    have hcard : 1 < (Finset.univ : Finset E).card := by
      rw [Finset.card_univ]
      omega
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hcard
    exact ⟨a, b, hab⟩
  by_cases hV : 3 < Nat.card V
  · exact whitney_threeConnected_or_edgeSeparation G hc hn hi hV
  · have hl := (G.loopless_bridgeless_of_graphicMatroid_connected hc hn).1
    rw [Nat.card_eq_fintype_card] at hV
    obtain ⟨e, f, hef, hp⟩ := whitney_parallel_of_small_vertices G hl (by omega) hE
    exact Or.inr (whitney_edgeSeparation_of_parallel G hE e f hef hp)

end WhitneyGeneralSeparationAlternative
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyNoSeparationInjectivity
variable {V E : Type*} [Fintype E]

theorem whitney_edgePair_injective_of_no_edgeSeparation
    (G : Network V E) (hE : 4 ≤ Fintype.card E)
    (hn : ¬ G.HasEdgeSeparation 2) :
    Function.Injective G.edgePair := by
  classical
  intro e f hp
  by_contra hef
  exact hn (whitney_edgeSeparation_of_parallel G hE e f hef hp)

end WhitneyNoSeparationInjectivity
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyStructuralAlternative
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_structural_alternative
    (G : Network V E)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hE : 4 ≤ Fintype.card E) :
    (∃ hl : ∀ e : E, G.tail e ≠ G.head e,
      IsVertexConnected (G.simpleSupport hl) 3 ∧
      Function.Injective G.edgePair) ∨ G.HasEdgeSeparation 2 := by
  classical
  by_cases hs : G.HasEdgeSeparation 2
  · exact Or.inr hs
  · rcases whitney_threeConnected_or_edgeSeparation_of_card G hc hi hE with h | h
    · obtain ⟨hl, hconn⟩ := h
      exact Or.inl ⟨hl, hconn, whitney_edgePair_injective_of_no_edgeSeparation G hE hs⟩
    · exact False.elim (hs h)

end WhitneyStructuralAlternative
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyIncidentRank
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
omit [Fintype E] [DecidableEq E] in
theorem whitney_incidentSubnetwork_rank_univ
    (G : Network V E) (S : Finset E) :
    (G.incidentSubnetwork S).edgeRank Finset.univ = G.edgeRank S := by
  classical
  calc
    _ = matroidNatRank (G.incidentSubnetwork S).graphicMatroid
        (Set.univ : Set (↥S)) := by
          simpa using ((G.incidentSubnetwork S).graphicMatroid_natRank Finset.univ).symm
    _ = matroidNatRank (G.restrictEdges S).graphicMatroid
        (Set.univ : Set (↥S)) := by
          unfold matroidNatRank; rw [G.incidentSubnetwork_graphicMatroid S]
    _ = (G.restrictEdges S).edgeRank Finset.univ := by
          simpa using (G.restrictEdges S).graphicMatroid_natRank Finset.univ
    _ = G.edgeRank S := G.edgeRank_restrictEdges_univ S
end WhitneyIncidentRank
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyConnectedIncidentRank
variable {V E : Type*} [Fintype V] [DecidableEq E]
omit [DecidableEq E] in
theorem whitney_incident_rank_of_connected
    (G : Network V E) (S : Finset E)
    (hS : S.Nonempty)
    (hc : ∀ u v, (G.incidentSubnetwork S).Reaches u v) :
    G.edgeRank S = (incidentVerticesFinset G S).card - 1 := by
  classical
  let K := G.incidentSubnetwork S
  obtain ⟨e, he⟩ := hS
  let a := K.tail ⟨e, he⟩
  have hr : K.edgeRank Finset.univ = Fintype.card (↥(incidentVerticesFinset G S)) - 1 := by
    apply K.edgeRank_eq_card_sub_one_of_reaches Finset.univ a
    intro v
    exact K.reaches_transfer_of_edgePaths (K.restrictEdges Finset.univ)
      (fun f => by
        let g : ↥(Finset.univ : Finset (↥S)) := ⟨f, Finset.mem_univ f⟩
        exact Relation.ReflTransGen.single (Or.inl ⟨g, rfl, rfl⟩)) (hc v a)
  change (G.incidentSubnetwork S).edgeRank Finset.univ = _ at hr
  rw [whitney_incidentSubnetwork_rank_univ, Fintype.card_coe] at hr
  exact hr
end WhitneyConnectedIncidentRank
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyConnectedPartitionLambda
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
open Classical in
theorem whitney_lambda_of_connected_partition
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hcA : ∀ u v, (G.incidentSubnetwork A).Reaches u v)
    (hcB : ∀ u v, (G.incidentSubnetwork B).Reaches u v)
    (hcG : ∀ u v, (G.incidentSubnetwork Finset.univ).Reaches u v) :
    matroidLambda G.graphicMatroid (A : Set E) =
      (incidentVerticesFinset G A ∩ incidentVerticesFinset G B).card - 1 := by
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
  have ha := whitney_incident_rank_of_connected G A hA hcA
  have hb := whitney_incident_rank_of_connected G B hB hcB
  have hU : (Finset.univ : Finset E).Nonempty := hA.mono (Finset.subset_univ A)
  have hg := whitney_incident_rank_of_connected G Finset.univ hU hcG
  obtain ⟨e, he⟩ := hA
  have hpA := Finset.card_pos.mpr ⟨G.tail e, (mem_incidentVerticesFinset G A _).mpr ⟨e, he,
      Or.inl rfl⟩⟩
  obtain ⟨f, hf⟩ := hB
  have hpB := Finset.card_pos.mpr ⟨G.tail f, (mem_incidentVerticesFinset G B _).mpr ⟨f, hf,
      Or.inl rfl⟩⟩
  have hpU : 0 < (incidentVerticesFinset G Finset.univ).card := Finset.card_pos.mpr ⟨G.tail e,
      (mem_incidentVerticesFinset G Finset.univ _).mpr ⟨e, Finset.mem_univ e, Or.inl rfl⟩⟩
  rw [G.graphicMatroid_lambda, hcomp, ha, hb, hg]
  omega
end WhitneyConnectedPartitionLambda
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyTwoContactLambda
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
theorem whitney_lambda_eq_one_of_two_contacts
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (S : Finset E) (hS : S.Nonempty) (hT : (Finset.univ \ S).Nonempty)
    (a b : V) (hab : a ≠ b)
    (hb : G.edgePartBoundary (S : Set E) = ({a, b} : Set V)) :
    matroidLambda G.graphicMatroid (S : Set E) = 1 := by
  classical
  let T := Finset.univ \ S
  have hu : S ∪ T = Finset.univ := by
    ext e
    simp [T]
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro e he ht
    exact (Finset.mem_sdiff.mp ht).2 he
  have hcomp : (T : Set E) = (S : Set E)ᶜ := by
    ext e
    simp [T]
  have hSc : ((S : Set E)ᶜ).Nonempty := by
    rw [← hcomp]
    obtain ⟨e, he⟩ := hT
    exact ⟨e, he⟩
  have hTc : ((T : Set E)ᶜ).Nonempty := by
    rw [hcomp, compl_compl]
    obtain ⟨e, he⟩ := hS
    exact ⟨e, he⟩
  have hcS := whitney_piece_connected G hc S hSc a b (le_of_eq hb)
  have hbT : G.edgePartBoundary (T : Set E) = ({a, b} : Set V) := by
    rw [hcomp, G.edgePartBoundary_compl, hb]
  have hcT := whitney_piece_connected G hc T hTc a b (le_of_eq hbT)
  have hcU : ∀ u v, (G.incidentSubnetwork Finset.univ).Reaches u v := by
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
  have hl := whitney_lambda_of_connected_partition G S T hu hd hS hT hcS hcT hcU
  have hn : (incidentVerticesFinset G S ∩ incidentVerticesFinset G T).card = 2 := by
    rw [← Set.ncard_coe_finset, Finset.coe_inter, ← whitney_partition_boundary_eq_inter G S T hu
        hd, hb]
    exact Set.ncard_eq_two.mpr ⟨a, b, hab, rfl⟩
  rw [hn] at hl
  exact hl

end WhitneyTwoContactLambda
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneySingletonChain
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_blockChain_indep_of_singleton_pieces [Finite E]
    (G : Network V E) (S : Finset E) (a b : V)
    (h : WhitneyBlockChain G S a b)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hs : ∀ P : Finset E,
      IsMaximalConnectedRestriction (G.graphicMatroid ↾ (S : Set E)) (P : Set E) →
      P.card = 1) :
    G.graphicMatroid.Indep (S : Set E) := by
  classical
  let := Fintype.ofFinite E
  let M := G.graphicMatroid ↾ (S : Set E)
  have hground : M.E = (S : Set E) := by simp [M]
  have hloop : ∀ e : M.E, ¬ M.IsLoop e.val := by
    intro e he
    have heG : G.graphicMatroid.IsLoop e.val := by
      rcases Matroid.restrict_isLoop_iff.mp he with ⟨_, heG | heG⟩
      · exact heG
      · exact False.elim (heG (by simp))
    exact hl e.val ((G.graphicMatroid_isLoop_iff e.val).mp heG)
  have hsingle : ∀ e : M.E, matroidComponentSupport M e = {e.val} := by
    intro e
    have heS : e.val ∈ S := by
      have he := e.property
      exact (Set.ext_iff.mp hground e.val).mp he
    obtain ⟨P, u, v, heP, hPS, huv, hp, hb, hm⟩ :=
      whitney_blockChain_intrinsic_coverage G S a b h e.val heS
    obtain ⟨x, hx⟩ := (isMaximalConnectedRestriction_iff_componentSupport M (P : Set E)).mp hm
    have hxe : SameMatroidComponent M x e :=
      (mem_matroidComponentSupport_iff M x e).mp (hx ▸ heP)
    have hcard := hs P hm
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hez : e.val = z := by simpa [hz] using heP
    apply Set.Subset.antisymm
    · intro y hy
      have hyE := matroidComponentSupport_subset_ground M e hy
      let t : M.E := ⟨y, hyE⟩
      have het := (mem_matroidComponentSupport_iff M e t).mp hy
      have hxt := sameMatroidComponent_trans M hxe het
      have hyP : y ∈ (P : Set E) := hx.symm ▸ (mem_matroidComponentSupport_iff M x t).mpr hxt
      simpa [hz, hez] using hyP
    · intro y hy
      have hye := Set.mem_singleton_iff.mp hy
      rw [hye]
      exact (mem_matroidComponentSupport_iff M e e).mpr (Or.inl rfl)
  have hi := whitney_indep_ground_of_singleton_components M hloop hsingle
  rw [hground] at hi
  exact (Matroid.restrict_indep_iff.mp hi).1

end WhitneySingletonChain
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneySingletonCycle
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_generalizedBlockCycle_isCircuit_of_singleton_pieces
    (G : Network V E)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (A B : Finset E) (a b : V)
    (h : WhitneyGeneralizedBlockCycle G A B a b)
    (hs : ∀ P : Finset E,
      (IsMaximalConnectedRestriction (G.graphicMatroid ↾ (A : Set E)) (P : Set E) ∨
       IsMaximalConnectedRestriction (G.graphicMatroid ↾ (B : Set E)) (P : Set E)) →
      P.card = 1) :
    G.graphicMatroid.IsCircuit (Set.univ : Set E) := by
  classical
  obtain ⟨hu, hd, hab, hi, hleft, hright⟩ := h
  have hiA := whitney_blockChain_indep_of_singleton_pieces G A a b hleft hl
    (fun P hp => hs P (Or.inl hp))
  have hiB := whitney_blockChain_indep_of_singleton_pieces G B b a hright hl
    (fun P hp => hs P (Or.inr hp))
  have hcomp : Finset.univ \ A = B := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro he
      have hm : e ∈ A ∪ B := by rw [hu]; exact Finset.mem_univ e
      exact (Finset.mem_union.mp hm).resolve_left he
    · intro he ha
      exact Finset.disjoint_left.mp hd ha he
  have hAc : (A : Set E)ᶜ = (B : Set E) := by
    ext e
    change e ∉ A ↔ e ∈ B
    rw [← hcomp]
    simp
  have hb : G.edgePartBoundary (A : Set E) = ({a, b} : Set V) := by
    change G.edgePartVertices (A : Set E) ∩ G.edgePartVertices (A : Set E)ᶜ = _
    rw [hAc]
    exact hi
  have haMem : a ∈ G.edgePartBoundary (A : Set E) := by rw [hb]; simp
  obtain ⟨⟨e, he, _⟩, ⟨g, hg, _⟩⟩ := haMem
  have hAn : A.Nonempty := ⟨e, he⟩
  have hBn : (Finset.univ \ A).Nonempty := ⟨g, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg⟩⟩
  have hLambda := whitney_lambda_eq_one_of_two_contacts G hc A hAn hBn a b hab hb
  have hY : G.graphicMatroid.E \ (A : Set E) = (B : Set E) := by
    rw [← hAc]
    ext e
    simp
  have hIY : G.graphicMatroid.Indep (G.graphicMatroid.E \ (A : Set E)) := hY.symm ▸ hiB
  have hC := whitney_ground_isCircuit_of_independent_partition G.graphicMatroid
    (Set.toFinite _) hc (A : Set E) (by simp) hiA hIY hLambda
  simpa using hC

end WhitneySingletonCycle
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyAugmentedPartitionProperties
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [Fintype V] in
theorem whitney_partition_boundary_symm [Finite V]
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B) :
    G.edgePartBoundary (A : Set E) = G.edgePartBoundary (B : Set E) := by
  let := Fintype.ofFinite V
  rw [whitney_partition_boundary_eq_inter G A B hu hd,
    whitney_partition_boundary_eq_inter G B A (by rw [Finset.union_comm]; exact hu) hd.symm,
    Set.inter_comm]

end WhitneyAugmentedPartitionProperties
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyGeneralizedCycleDichotomy
open scoped Matroid
open Theorie.Matroides
variable {V E : Type*} [Fintype V] [Fintype E]

open Classical in
theorem whitney_generalizedBlockCycle_dichotomy
    (G : Network V E)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (A B : Finset E) (a b : V)
    (h : WhitneyGeneralizedBlockCycle G A B a b)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    G.graphicMatroid.IsCircuit (Set.univ : Set E) ∨
      ∃ (P : Finset E) (x y : V),
        G.IsGraphicBlockCandidate P ∧ 2 ≤ P.card ∧
        P.card + 1 < Fintype.card E ∧ x ≠ y ∧
        G.edgePartBoundary (P : Set E) = ({x,y} : Set V) := by
  by_cases hs : ∀ P : Finset E,
    (IsMaximalConnectedRestriction (G.graphicMatroid ↾ (A : Set E)) (P : Set E) ∨
     IsMaximalConnectedRestriction (G.graphicMatroid ↾ (B : Set E)) (P : Set E)) →
    P.card = 1
  · exact Or.inl (whitney_generalizedBlockCycle_isCircuit_of_singleton_pieces G hc hl A B a b h hs)
  · push Not at hs
    obtain ⟨P, hp, hn⟩ := hs
    obtain ⟨hblock, hsmall, x, y, hxy, hb⟩ :=
      whitney_generalizedBlockCycle_intrinsic_pieces G A B a b h hA hB P hp
    have hpos : 0 < P.card := Finset.card_pos.mpr hblock.1
    exact Or.inr ⟨P, x, y, hblock, by omega, hsmall, hxy, hb⟩

end WhitneyGeneralizedCycleDichotomy
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySeparationDichotomy
open Theorie.Matroides
variable {V E : Type*} [Fintype V] [Fintype E]

open Classical in
theorem whitney_edgeSeparation_dichotomy
    (G : Network V E)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hs : G.HasEdgeSeparation 2) :
    G.graphicMatroid.IsCircuit (Set.univ : Set E) ∨
      ∃ (P : Finset E) (x y : V),
        G.IsGraphicBlockCandidate P ∧ 2 ≤ P.card ∧
        P.card + 1 < Fintype.card E ∧ x ≠ y ∧
        G.edgePartBoundary (P : Set E) = ({x,y} : Set V) := by
  obtain ⟨X, hX⟩ := hs
  obtain ⟨A, B, a, b, hAX, hBX, hcycle⟩ :=
    whitney_generalizedBlockCycle_of_edgeSeparation G hc X hX
  obtain ⟨⟨e, he, g, hg, heg⟩, ⟨i, hi, j, hj, hij⟩, _⟩ := hX
  have heA : e ∈ A := by
    change e ∈ (A : Set E)
    rw [hAX]
    exact he
  have hgA : g ∈ A := by
    change g ∈ (A : Set E)
    rw [hAX]
    exact hg
  have hiB : i ∈ B := by
    change i ∈ (B : Set E)
    rw [hBX]
    exact hi
  have hjB : j ∈ B := by
    change j ∈ (B : Set E)
    rw [hBX]
    exact hj
  have hA : 2 ≤ A.card := by
    have hsub : ({e,g} : Finset E) ⊆ A := by simp [Finset.insert_subset_iff, heA, hgA]
    have hcard := Finset.card_le_card hsub
    simpa [heg] using hcard
  have hB : 2 ≤ B.card := by
    have hsub : ({i,j} : Finset E) ⊆ B := by simp [Finset.insert_subset_iff, hiB, hjB]
    have hcard := Finset.card_le_card hsub
    simpa [hij] using hcard
  exact whitney_generalizedBlockCycle_dichotomy G hc hl A B a b hcycle hA hB

end WhitneySeparationDichotomy
end Theorie.Reseaux
