/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.WhitneyDisjointUnion

/-!
# Whitney block decomposition

Circuit confinement, recursive decomposition into graphic blocks,
canonical block networks, transport and reduction to local blocks.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

section BlockCircuitConfinement

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] [Fintype V] in
theorem whitney_circuits_confined_of_separator [Finite E] [Finite V]
    (G : Network V E) (S : Set E) (b : V)
    (hB : G.edgePartBoundary S ⊆ ({b} : Set V))
    (C : Finset E) (hC : IsCircuit G C) :
    (C : Set E) ⊆ S ∨ (C : Set E) ⊆ Sᶜ := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite V
  exact circuits_confined_of_stable_projection G S
    (fun x hx => restrictVector_mem_cycle_of_separator G S b hB x hx)
    C hC

end BlockCircuitConfinement

end Theorie.Reseaux

namespace Theorie.Reseaux

open scoped Matroid
open Theorie.Matroides

section BlockMatroidConfinement

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_matroid_circuits_confined_of_separator [Finite E]
    (G : Network V E) (S : Set E) (b : V)
    (hB : G.edgePartBoundary S ⊆ ({b} : Set V))
    (C : Set E) (hC : G.graphicMatroid.IsCircuit C) :
    C ⊆ S ∨ C ⊆ Sᶜ := by
  classical
  let := Fintype.ofFinite E
  have hc : IsCircuit G C.toFinite.toFinset := by
    apply (G.graphicMatroid_isCircuit_iff C.toFinite.toFinset).mp
    simpa only [Set.Finite.coe_toFinset] using hC
  simpa only [Set.Finite.coe_toFinset] using
    whitney_circuits_confined_of_separator G S b hB C.toFinite.toFinset hc

omit [Fintype E] in
theorem whitney_matroid_disjointSum_of_separator [Finite E]
    (G : Network V E) (S : Set E) (b : V)
    (hB : G.edgePartBoundary S ⊆ ({b} : Set V)) :
    G.graphicMatroid =
      (G.graphicMatroid ↾ S).disjointSum (G.graphicMatroid ↾ Sᶜ)
        (by simpa using (disjoint_compl_right : Disjoint S Sᶜ)) := by
  classical
  let := Fintype.ofFinite E
  have hu : S ∪ Sᶜ = G.graphicMatroid.E := by
    rw [G.graphicMatroid_ground, Set.union_compl_self]
  have hind : ∀ I : Set E,
      ((G.graphicMatroid ↾ S).disjointSum (G.graphicMatroid ↾ Sᶜ)
        (by simpa using (disjoint_compl_right : Disjoint S Sᶜ))).Indep I ↔
        G.graphicMatroid.Indep (I ∩ S) ∧ G.graphicMatroid.Indep (I ∩ Sᶜ) ∧
          I ⊆ G.graphicMatroid.E := by
    intro I
    simp [Matroid.disjointSum_indep_iff, Matroid.restrict_indep_iff, hu]
  apply Matroid.ext_indep
  · simpa only [Matroid.disjointSum_ground_eq, Matroid.restrict_ground_eq] using hu.symm
  intro I hI
  rw [hind]
  constructor
  · intro hi
    exact ⟨hi.subset Set.inter_subset_left, hi.subset Set.inter_subset_left, hI⟩
  · rintro ⟨hiS, hiSc, _⟩
    apply (Matroid.indep_iff_forall_subset_not_isCircuit hI).mpr
    intro C hCI hC
    rcases whitney_matroid_circuits_confined_of_separator G S b hB C hC with hCS | hCSc
    · exact hC.not_indep (hiS.subset (fun _ hx => ⟨hCI hx, hCS hx⟩))
    · exact hC.not_indep (hiSc.subset (fun _ hx => ⟨hCI hx, hCSc hx⟩))

end BlockMatroidConfinement

end Theorie.Reseaux

namespace Theorie.Reseaux

open scoped Matroid
open Theorie.Matroides

section GraphicBlockConfinement

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype E] in
theorem whitney_graphicBlock_confined_of_separator [Finite E]
    (G : Network V E) (S : Set E) (b : V)
    (hB : G.edgePartBoundary S ⊆ ({b} : Set V))
    (A : Finset E) (hA : G.IsGraphicBlock A) :
    (A : Set E) ⊆ S ∨ (A : Set E) ⊆ Sᶜ := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨e, he⟩ := (G.isGraphicBlock_iff_componentSupport A).mp hA
  rw [he]
  exact whitney_componentSupport_partition_of_circuits G.graphicMatroid S
    (fun C hC => whitney_matroid_circuits_confined_of_separator G S b hB C hC) e

end GraphicBlockConfinement

end Theorie.Reseaux

namespace Theorie.Reseaux

open scoped Matroid
open Theorie.Matroides

section TerminalGraphicBlock

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_graphicBlock_of_separating_candidate [Finite E]
    (G : Network V E) (S : Finset E)
    (hc : ∀ C : Set E, G.graphicMatroid.IsCircuit C →
      C ⊆ (S : Set E) ∨ C ⊆ (S : Set E)ᶜ)
    (hS : G.IsGraphicBlockCandidate S) :
    G.IsGraphicBlock S := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨hne, hconn⟩ :=
    (G.isGraphicBlockCandidate_iff_restrict_connected S).mp hS
  obtain ⟨x, hx⟩ := hne
  have hg : (S : Set E) ⊆ G.graphicMatroid.E := by
    rw [G.graphicMatroid_ground]
    exact Set.subset_univ _
  let e : G.graphicMatroid.E := ⟨x, hg hx⟩
  have he : e.val ∈ (S : Set E) := hx
  have h₁ : (S : Set E) ⊆ matroidComponentSupport G.graphicMatroid e :=
    subset_matroidComponentSupport_of_restrict_connected
      G.graphicMatroid (S : Set E) hg hconn e he
  have h₂ : matroidComponentSupport G.graphicMatroid e ⊆ (S : Set E) :=
    whitney_componentSupport_confined_of_circuits
      G.graphicMatroid (S : Set E) hc e he
  exact (G.isGraphicBlock_iff_componentSupport S).mpr
    ⟨e, Set.Subset.antisymm h₁ h₂⟩

end TerminalGraphicBlock

end Theorie.Reseaux

namespace Theorie.Reseaux

open scoped Matroid
open Theorie.Matroides

section IncidentSubnetworkCircuitTransport

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_incidentSubnetwork_circuit_iff [Finite E]
    (G : Network V E) (S : Finset E) (C : Set (↥S)) :
    (G.incidentSubnetwork S).graphicMatroid.IsCircuit C ↔
      G.graphicMatroid.IsCircuit (Set.image Subtype.val C) := by
  classical
  let := Fintype.ofFinite E
  let M := (G.incidentSubnetwork S).graphicMatroid
  let f : (↥S) ↪ E := Function.Embedding.subtype _
  have hmap : M.mapEmbedding f = G.graphicMatroid ↾ (S : Set E) := by
    dsimp [M, f]
    rw [G.incidentSubnetwork_graphicMatroid S]
    exact G.restrictEdges_graphicMatroid_map S
  have hCE : C ⊆ M.E := by
    dsimp [M]
    exact Set.subset_univ _
  have hS : (S : Set E) ⊆ G.graphicMatroid.E := by
    rw [G.graphicMatroid_ground]
    exact Set.subset_univ _
  have hCS : Set.image Subtype.val C ⊆ (S : Set E) := by
    rintro x ⟨e, _, rfl⟩
    exact e.property
  change M.IsCircuit C ↔ G.graphicMatroid.IsCircuit (Set.image f C)
  rw [← matroid_mapEmbedding_image_isCircuit_iff M f C hCE, hmap,
    Matroid.restrict_isCircuit_iff hS]
  exact ⟨fun h => h.1, fun h => ⟨h, hCS⟩⟩

end IncidentSubnetworkCircuitTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

open scoped Matroid

section RecursiveBlockConfinement

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_partition_preserves_circuit_confinement [Finite E]
    (G : Network V E) (S A B : Finset E)
    (T : Set (↥S)) (b : ↥(incidentVerticesFinset G S))
    (hc : ∀ C : Set E, G.graphicMatroid.IsCircuit C →
      C ⊆ (S : Set E) ∨ C ⊆ (S : Set E)ᶜ)
    (hu : A ∪ B = S)
    (hp : ∀ e : ↥S, (e.val ∈ A ↔ e ∈ T) ∧
      (e.val ∈ B ↔ e ∉ T))
    (hB : (G.incidentSubnetwork S).edgePartBoundary T ⊆ ({b} : Set _)) :
    (∀ C : Set E, G.graphicMatroid.IsCircuit C →
      C ⊆ (A : Set E) ∨ C ⊆ (A : Set E)ᶜ) ∧
    (∀ C : Set E, G.graphicMatroid.IsCircuit C →
      C ⊆ (B : Set E) ∨ C ⊆ (B : Set E)ᶜ) := by
  classical
  let := Fintype.ofFinite E
  have hAS : A ⊆ S := by
    rw [← hu]
    exact Finset.subset_union_left
  have hBS : B ⊆ S := by
    rw [← hu]
    exact Finset.subset_union_right
  have hsplit : ∀ C : Set E, G.graphicMatroid.IsCircuit C →
      C ⊆ (A : Set E) ∨ C ⊆ (B : Set E) ∨ C ⊆ (S : Set E)ᶜ := by
    intro C hC
    rcases hc C hC with hCS | hCS
    · let D : Set (↥S) := Set.preimage Subtype.val C
      have hDC : Set.image Subtype.val D = C := by
        ext x
        constructor
        · rintro ⟨e, he, rfl⟩
          exact he
        · intro hx
          exact ⟨⟨x, hCS hx⟩, hx, rfl⟩
      have hD : (G.incidentSubnetwork S).graphicMatroid.IsCircuit D := by
        apply (whitney_incidentSubnetwork_circuit_iff G S D).mpr
        rw [hDC]
        exact hC
      rcases whitney_matroid_circuits_confined_of_separator
          (G.incidentSubnetwork S) T b hB D hD with hleft | hright
      · left
        intro x hx
        let e : ↥S := ⟨x, hCS hx⟩
        exact (hp e).1.mpr (hleft (show e ∈ D from hx))
      · right; left
        intro x hx
        let e : ↥S := ⟨x, hCS hx⟩
        exact (hp e).2.mpr (hright (show e ∈ D from hx))
    · exact Or.inr (Or.inr hCS)
  constructor
  · intro C hC
    rcases hsplit C hC with hA | hB | hS
    · exact Or.inl hA
    · right
      intro x hx hxA
      let e : ↥S := ⟨x, hAS hxA⟩
      exact ((hp e).2.mp (hB hx)) ((hp e).1.mp hxA)
    · exact Or.inr (fun x hx hxA => (hS hx) (hAS hxA))
  · intro C hC
    rcases hsplit C hC with hA | hB | hS
    · right
      intro x hx hxB
      let e : ↥S := ⟨x, hBS hxB⟩
      exact ((hp e).2.mp hxB) ((hp e).1.mp (hA hx))
    · exact Or.inl hB
    · exact Or.inr (fun x hx hxB => (hS hx) (hBS hxB))

end RecursiveBlockConfinement

end Theorie.Reseaux

namespace Theorie.Reseaux

open scoped Matroid

section RecursiveBlockDecompositionStep

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_recursive_block_decomposition_step [Finite E]
    (G : Network V E) (S : Finset E)
    (hS : S.Nonempty) (hn : ¬ G.IsGraphicBlockCandidate S)
    (hc : ∀ C : Set E, G.graphicMatroid.IsCircuit C →
      C ⊆ (S : Set E) ∨ C ⊆ (S : Set E)ᶜ) :
    ∃ (T : Set (↥S)) (b : ↥(incidentVerticesFinset G S))
      (A B : Finset E),
      A.Nonempty ∧ B.Nonempty ∧ A ∪ B = S ∧ Disjoint A B ∧
      A.card < S.card ∧ B.card < S.card ∧
      (∀ e : ↥S, (e.val ∈ A ↔ e ∈ T) ∧
        (e.val ∈ B ↔ e ∉ T)) ∧
      (G.incidentSubnetwork S).edgePartBoundary T ⊆ ({b} : Set _) ∧
      (whitneyBoundarySplit (G.incidentSubnetwork S) T b).edgePartBoundary T = ∅ ∧
      WhitneyTwoIsomorphic (G.incidentSubnetwork S)
        (whitneyBoundarySplit (G.incidentSubnetwork S) T b)
        (Equiv.refl (↥S)) ∧
      (∀ C : Set E, G.graphicMatroid.IsCircuit C →
        C ⊆ (A : Set E) ∨ C ⊆ (A : Set E)ᶜ) ∧
      (∀ C : Set E, G.graphicMatroid.IsCircuit C →
        C ⊆ (B : Set E) ∨ C ⊆ (B : Set E)ᶜ) := by
  let := Fintype.ofFinite E
  obtain ⟨T, b, A, B, hA, hB, hu, hd, hAl, hBl, hp, hb, hsep, hw⟩ :=
    whitney_incident_block_decomposition_step G S hS hn
  obtain ⟨hcA, hcB⟩ :=
    whitney_partition_preserves_circuit_confinement G S A B T b hc hu hp hb
  exact ⟨T, b, A, B, hA, hB, hu, hd, hAl, hBl, hp, hb, hsep, hw, hcA, hcB⟩

end RecursiveBlockDecompositionStep

end Theorie.Reseaux

namespace Theorie.Reseaux

section BlockDecompositionTree

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- A recursive decomposition of a network by joining blocks at vertices. -/
inductive WhitneyBlockDecomposition (G : Network V E) : Finset E → Prop where
  | leaf (S : Finset E) (hS : G.IsGraphicBlock S) :
      WhitneyBlockDecomposition G S
  | split (S A B : Finset E)
      (T : Set (↥S)) (b : ↥(incidentVerticesFinset G S))
      (hA : A.Nonempty) (hB : B.Nonempty)
      (hu : A ∪ B = S) (hd : Disjoint A B)
      (hAl : A.card < S.card) (hBl : B.card < S.card)
      (hp : ∀ e : ↥S, (e.val ∈ A ↔ e ∈ T) ∧
        (e.val ∈ B ↔ e ∉ T))
      (hb : (G.incidentSubnetwork S).edgePartBoundary T ⊆ ({b} : Set _))
      (hsep : (whitneyBoundarySplit (G.incidentSubnetwork S) T b).edgePartBoundary T = ∅)
      (hw : WhitneyTwoIsomorphic (G.incidentSubnetwork S)
        (whitneyBoundarySplit (G.incidentSubnetwork S) T b)
        (Equiv.refl (↥S)))
      (ha : WhitneyBlockDecomposition G A)
      (hc : WhitneyBlockDecomposition G B) :
      WhitneyBlockDecomposition G S

end BlockDecompositionTree

end Theorie.Reseaux

namespace Theorie.Reseaux

open scoped Matroid

section BlockDecompositionExistence

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_blockDecomposition_exists [Finite E]
  (G : Network V E) (S : Finset E)
  (hS : S.Nonempty)
  (hc : ∀ C : Set E, G.graphicMatroid.IsCircuit C →
    C ⊆ (S : Set E) ∨ C ⊆ (S : Set E)ᶜ) :
  WhitneyBlockDecomposition G S := by
  classical
  let := Fintype.ofFinite E
  revert hS hc
  refine Finset.strongInductionOn S ?_
  intro S ih hS hc
  by_cases h : G.IsGraphicBlockCandidate S
  · exact WhitneyBlockDecomposition.leaf S
      (whitney_graphicBlock_of_separating_candidate G S hc h)
  · obtain ⟨T, b, A, B, hA, hB, hu, hd, hAl, hBl, hp, hb, hsep, hw, hcA, hcB⟩ :=
      whitney_recursive_block_decomposition_step G S hS h hc
    have hAS : A ⊆ S := by
      rw [← hu]
      exact Finset.subset_union_left
    have hBS : B ⊆ S := by
      rw [← hu]
      exact Finset.subset_union_right
    have hAss : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hAS, by
      intro heq
      exact (Nat.ne_of_lt hAl) (congrArg Finset.card heq)⟩
    have hBss : B ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hBS, by
      intro heq
      exact (Nat.ne_of_lt hBl) (congrArg Finset.card heq)⟩
    exact WhitneyBlockDecomposition.split S A B T b hA hB hu hd
      hAl hBl hp hb hsep hw (ih A hAss hA hcA) (ih B hBss hB hcB)

end BlockDecompositionExistence

end Theorie.Reseaux

namespace Theorie.Reseaux

open scoped Matroid

section GlobalBlockDecompositionExistence

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_blockDecomposition_univ
    (G : Network V E) (hE : Nonempty E) :
    WhitneyBlockDecomposition G (Finset.univ : Finset E) := by
  classical
  apply whitney_blockDecomposition_exists G
  · obtain ⟨e⟩ := hE
    exact ⟨e, Finset.mem_univ e⟩
  · intro C _
    left
    simp

theorem whitney_blockDecomposition_empty_or_univ
    (G : Network V E) :
    IsEmpty E ∨ WhitneyBlockDecomposition G (Finset.univ : Finset E) := by
  classical
  by_cases hE : Nonempty E
  · exact Or.inr (whitney_blockDecomposition_univ G hE)
  · left
    exact ⟨fun e => hE ⟨e⟩⟩

end GlobalBlockDecompositionExistence

end Theorie.Reseaux

namespace Theorie.Reseaux

section BlockDecompositionCoverage

variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem whitney_blockDecomposition_covers
    (G : Network V E) (S : Finset E)
    (h : WhitneyBlockDecomposition G S) :
    ∀ e ∈ S, ∃ A : Finset E,
      G.IsGraphicBlock A ∧ A ⊆ S ∧ e ∈ A := by
  classical
  induction h with
  | leaf S hS =>
    intro e he
    exact ⟨S, hS, fun _ hx => hx, he⟩
  | split S A B T b hA hB hu hd hAl hBl hp hb hsep hw ha hc ihA ihB =>
    intro e he
    have heAB : e ∈ A ∪ B := by rw [hu]; exact he
    rcases Finset.mem_union.mp heAB with heA | heB
    · obtain ⟨D, hD, hDA, heD⟩ := ihA e heA
      refine ⟨D, hD, ?_, heD⟩
      intro x hx
      rw [← hu]
      exact Finset.mem_union.mpr (Or.inl (hDA hx))
    · obtain ⟨D, hD, hDB, heD⟩ := ihB e heB
      refine ⟨D, hD, ?_, heD⟩
      intro x hx
      rw [← hu]
      exact Finset.mem_union.mpr (Or.inr (hDB hx))

end BlockDecompositionCoverage

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie.Matroides

section BlockDecompositionUniqueness

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_blockDecomposition_covers_unique [Finite E]
    (G : Network V E) (S : Finset E)
    (h : WhitneyBlockDecomposition G S) :
    ∀ e ∈ S, ∃! A : Finset E,
      G.IsGraphicBlock A ∧ A ⊆ S ∧ e ∈ A := by
  let := Fintype.ofFinite E
  intro e he
  obtain ⟨A, hA, hAS, heA⟩ := whitney_blockDecomposition_covers G S h e he
  refine ⟨A, ⟨hA, hAS, heA⟩, ?_⟩
  intro B hB
  exact whitney_graphicBlock_eq_of_common_edge G B A hB.1 hA e hB.2.2 heA

end BlockDecompositionUniqueness

end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlocks
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype E] in
theorem whitney_exists_unique_graphicBlock [Finite E]
    (G : Network V E) (e : E) :
    ∃! A : Finset E, G.IsGraphicBlock A ∧ e ∈ A := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨A, hA, hu⟩ := whitney_blockDecomposition_covers_unique G Finset.univ
    (whitney_blockDecomposition_univ G ⟨e⟩) e (Finset.mem_univ e)
  refine ⟨A, ⟨hA.1, hA.2.2⟩, ?_⟩
  intro B hB
  exact hu B ⟨hB.1, Finset.subset_univ B, hB.2⟩

/-- A chosen block in the decomposition containing the given edge. -/
noncomputable def whitneyEdgeBlock (G : Network V E) (e : E) : Finset E :=
  Classical.choose (whitney_exists_unique_graphicBlock G e).exists

omit [DecidableEq E] in
theorem whitneyEdgeBlock_spec (G : Network V E) (e : E) :
    G.IsGraphicBlock (whitneyEdgeBlock G e) ∧ e ∈ whitneyEdgeBlock G e := by
  classical
  exact Classical.choose_spec (whitney_exists_unique_graphicBlock G e).exists

omit [DecidableEq E] in
theorem whitneyEdgeBlock_eq (G : Network V E) (e : E) (A : Finset E)
    (hA : G.IsGraphicBlock A) (he : e ∈ A) : whitneyEdgeBlock G e = A := by
  classical
  exact whitney_graphicBlock_eq_of_common_edge G _ A
    (whitneyEdgeBlock_spec G e).1 hA e (whitneyEdgeBlock_spec G e).2 he

end WhitneyCanonicalBlocks
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockContainment
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitneyEdgeBlock_subset_of_decomposition
    (G : Network V E) (S : Finset E)
    (h : WhitneyBlockDecomposition G S) (e : E) (he : e ∈ S) :
    whitneyEdgeBlock G e ⊆ S := by
  obtain ⟨A, hA, hAS, heA⟩ := whitney_blockDecomposition_covers G S h e he
  rw [whitneyEdgeBlock_eq G e A hA heA]
  exact hAS

omit [DecidableEq E] in
theorem whitneyEdgeBlock_eq_iff_mem
    (G : Network V E) (e f : E) :
    whitneyEdgeBlock G e = whitneyEdgeBlock G f ↔ f ∈ whitneyEdgeBlock G e := by
  classical
  constructor
  · intro h
    rw [h]
    exact (whitneyEdgeBlock_spec G f).2
  · intro h
    exact (whitneyEdgeBlock_eq G f _ (whitneyEdgeBlock_spec G e).1 h).symm

end WhitneyCanonicalBlockContainment
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockNetwork
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The vertex type consisting of endpoints of edges of a canonical block. -/
abbrev WhitneyCanonicalBlockVertices (G : Network V E) (S : Finset E) : Type _ :=
  Σ A : {A : Finset E // G.IsGraphicBlock A ∧ A ⊆ S},
    ↥(incidentVerticesFinset G A.val)

/-- The network obtained by restricting to one canonical block. -/
noncomputable def whitneyCanonicalBlockNetwork
    (G : Network V E) (S : Finset E)
    (h : WhitneyBlockDecomposition G S) :
    Network (WhitneyCanonicalBlockVertices G S) (↥S) where
  tail e :=
    ⟨⟨whitneyEdgeBlock G e.val, (whitneyEdgeBlock_spec G e.val).1,
      whitneyEdgeBlock_subset_of_decomposition G S h e.val e.property⟩,
      ⟨G.tail e.val, (mem_incidentVerticesFinset G _ _).mpr
        ⟨e.val, (whitneyEdgeBlock_spec G e.val).2, Or.inl rfl⟩⟩⟩
  head e :=
    ⟨⟨whitneyEdgeBlock G e.val, (whitneyEdgeBlock_spec G e.val).1,
      whitneyEdgeBlock_subset_of_decomposition G S h e.val e.property⟩,
      ⟨G.head e.val, (mem_incidentVerticesFinset G _ _).mpr
        ⟨e.val, (whitneyEdgeBlock_spec G e.val).2, Or.inr rfl⟩⟩⟩

end WhitneyCanonicalBlockNetwork
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockLeaf
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype E] in
theorem whitneyCanonicalBlock_leaf_index_eq [Finite E]
    (G : Network V E) (S : Finset E) (hS : G.IsGraphicBlock S)
    (A : {A : Finset E // G.IsGraphicBlock A ∧ A ⊆ S}) :
    A.val = S := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨e, he⟩ := A.property.1.1.1
  exact whitney_graphicBlock_eq_of_common_edge G A.val S
    A.property.1 hS e he (A.property.2 he)

/-- The vertex correspondence between a canonical block and a leaf of the decomposition. -/
noncomputable def whitneyCanonicalBlockLeafVertexEquiv
    (G : Network V E) (S : Finset E) (hS : G.IsGraphicBlock S) :
    WhitneyCanonicalBlockVertices G S ≃ ↥(incidentVerticesFinset G S) where
  toFun x := ⟨x.2.val, by
    have hx : x.2.val ∈ incidentVerticesFinset G x.1.val := x.2.property
    have heq := congrArg (incidentVerticesFinset G) (whitneyCanonicalBlock_leaf_index_eq G S hS x.1)
    exact (congrArg (fun T : Finset V => x.2.val ∈ T) heq).mp hx⟩
  invFun v := ⟨⟨S, hS, Finset.Subset.rfl⟩, v⟩
  left_inv x := by
    obtain ⟨A, v⟩ := x
    have hA : A = ⟨S, hS, Finset.Subset.rfl⟩ :=
      Subtype.ext (whitneyCanonicalBlock_leaf_index_eq G S hS A)
    subst A
    rfl
  right_inv _v := Subtype.ext rfl

end WhitneyCanonicalBlockLeaf
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalLeafIsomorphism
noncomputable instance whitneyCanonicalBlockVerticesFintype {V E : Type*} [Fintype V] [Fintype E]
    (G : Network V E) (S : Finset E) : Fintype (WhitneyCanonicalBlockVertices G S) :=
  Fintype.ofFinite _
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitneyCanonicalBlock_leaf_twoIsomorphic
    (G : Network V E) (S : Finset E) (hS : G.IsGraphicBlock S)
    (h : WhitneyBlockDecomposition G S) :
    WhitneyTwoIsomorphic (whitneyCanonicalBlockNetwork G S h)
      (G.incidentSubnetwork S) (Equiv.refl (↥S)) := by
  classical
  apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ _
    (whitneyCanonicalBlockLeafVertexEquiv G S hS) (Equiv.refl (↥S))
  intro e
  left
  constructor
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    rfl

end WhitneyCanonicalLeafIsomorphism
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockPartition
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitneyCanonicalBlock_partition_confined [Finite E]
    (G : Network V E) (S A B C : Finset E)
    (hu : A ∪ B = S)
    (ha : WhitneyBlockDecomposition G A)
    (hb : WhitneyBlockDecomposition G B)
    (hc : G.IsGraphicBlock C) (hCS : C ⊆ S) :
    C ⊆ A ∨ C ⊆ B := by
  let := Fintype.ofFinite E
  obtain ⟨e, he⟩ := hc.1.1
  have heS : e ∈ S := hCS he
  have heU : e ∈ A ∪ B := by simpa only [hu] using heS
  have heC := whitneyEdgeBlock_eq G e C hc he
  rcases Finset.mem_union.mp heU with heA | heB
  · left
    rw [← heC]
    exact whitneyEdgeBlock_subset_of_decomposition G A ha e heA
  · right
    rw [← heC]
    exact whitneyEdgeBlock_subset_of_decomposition G B hb e heB

end WhitneyCanonicalBlockPartition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockInclusion
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem whitneyCanonicalBlock_partition_exclusive
    (G : Network V E) (A B C : Finset E)
    (hd : Disjoint A B) (hc : G.IsGraphicBlock C)
    (hA : C ⊆ A) (hB : C ⊆ B) : False := by
  obtain ⟨e, he⟩ := hc.1.1
  exact (Finset.disjoint_left.mp hd) (hA he) (hB he)

/-- Include a vertex of a canonical block into the ambient network. -/
def whitneyCanonicalBlockVertexInclusion
    (G : Network V E) (A S : Finset E) (hAS : A ⊆ S) :
    WhitneyCanonicalBlockVertices G A → WhitneyCanonicalBlockVertices G S :=
  fun x => ⟨⟨x.1.val, x.1.property.1, x.1.property.2.trans hAS⟩, x.2⟩

omit [Fintype E] [DecidableEq E] in
theorem whitneyCanonicalBlockVertexInclusion_injective
    (G : Network V E) (A S : Finset E) (hAS : A ⊆ S) :
    Function.Injective (whitneyCanonicalBlockVertexInclusion G A S hAS) := by
  rintro ⟨a, v⟩ ⟨b, w⟩ h
  have hab : a = b := Subtype.ext (congrArg (fun x : WhitneyCanonicalBlockVertices G S => x.1.val)
      h)
  subst b
  have hvw : v = w := Subtype.ext (congrArg (fun x : WhitneyCanonicalBlockVertices G S => x.2.val)
      h)
  subst w
  rfl

end WhitneyCanonicalBlockInclusion
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockVertexPartition
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitneyCanonicalBlockVertexPartition_bijective [Finite E]
    (G : Network V E) (S A B : Finset E)
    (hu : A ∪ B = S) (hd : Disjoint A B)
    (ha : WhitneyBlockDecomposition G A)
    (hb : WhitneyBlockDecomposition G B)
    (hAS : A ⊆ S) (hBS : B ⊆ S) :
    Function.Bijective (Sum.elim
      (whitneyCanonicalBlockVertexInclusion G A S hAS)
      (whitneyCanonicalBlockVertexInclusion G B S hBS)) := by
  let := Fintype.ofFinite E
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        exact congrArg Sum.inl (whitneyCanonicalBlockVertexInclusion_injective G A S hAS h)
      | inr y =>
        have he : x.1.val = y.1.val :=
          congrArg (fun z : WhitneyCanonicalBlockVertices G S => z.1.val) h
        exact False.elim (whitneyCanonicalBlock_partition_exclusive G A B x.1.val hd
          x.1.property.1 x.1.property.2 (he.symm ▸ y.1.property.2))
    | inr x =>
      cases y with
      | inl y =>
        have he : y.1.val = x.1.val :=
          congrArg (fun z : WhitneyCanonicalBlockVertices G S => z.1.val) h.symm
        exact False.elim (whitneyCanonicalBlock_partition_exclusive G A B y.1.val hd
          y.1.property.1 y.1.property.2 (he.symm ▸ x.1.property.2))
      | inr y =>
        exact congrArg Sum.inr (whitneyCanonicalBlockVertexInclusion_injective G B S hBS h)
  · rintro ⟨C, v⟩
    rcases whitneyCanonicalBlock_partition_confined G S A B C.val hu ha hb
      C.property.1 C.property.2 with hA | hB
    · exact ⟨Sum.inl ⟨⟨C.val, C.property.1, hA⟩, v⟩, rfl⟩
    · exact ⟨Sum.inr ⟨⟨C.val, C.property.1, hB⟩, v⟩, rfl⟩

end WhitneyCanonicalBlockVertexPartition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockPartitionEquiv
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The vertex equivalence for the restriction to one of the canonical partition parts. -/
noncomputable def whitneyCanonicalBlockPartitionVertexEquiv
    (G : Network V E) (S A B : Finset E)
    (hu : A ∪ B = S) (hd : Disjoint A B)
    (ha : WhitneyBlockDecomposition G A)
    (hb : WhitneyBlockDecomposition G B)
    (hAS : A ⊆ S) (hBS : B ⊆ S) :
    (WhitneyCanonicalBlockVertices G A ⊕ WhitneyCanonicalBlockVertices G B) ≃
      WhitneyCanonicalBlockVertices G S :=
  Equiv.ofBijective
    (Sum.elim (whitneyCanonicalBlockVertexInclusion G A S hAS)
      (whitneyCanonicalBlockVertexInclusion G B S hBS))
    (whitneyCanonicalBlockVertexPartition_bijective G S A B hu hd ha hb hAS hBS)

@[simp] theorem whitneyCanonicalBlockPartitionVertexEquiv_inl
    (G : Network V E) (S A B : Finset E)
    (hu : A ∪ B = S) (hd : Disjoint A B)
    (ha : WhitneyBlockDecomposition G A)
    (hb : WhitneyBlockDecomposition G B)
    (hAS : A ⊆ S) (hBS : B ⊆ S)
    (x : WhitneyCanonicalBlockVertices G A) :
    whitneyCanonicalBlockPartitionVertexEquiv G S A B hu hd ha hb hAS hBS (Sum.inl x) =
      whitneyCanonicalBlockVertexInclusion G A S hAS x := rfl

@[simp] theorem whitneyCanonicalBlockPartitionVertexEquiv_inr
    (G : Network V E) (S A B : Finset E)
    (hu : A ∪ B = S) (hd : Disjoint A B)
    (ha : WhitneyBlockDecomposition G A)
    (hb : WhitneyBlockDecomposition G B)
    (hAS : A ⊆ S) (hBS : B ⊆ S)
    (x : WhitneyCanonicalBlockVertices G B) :
    whitneyCanonicalBlockPartitionVertexEquiv G S A B hu hd ha hb hAS hBS (Sum.inr x) =
      whitneyCanonicalBlockVertexInclusion G B S hBS x := rfl

end WhitneyCanonicalBlockPartitionEquiv
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockPartitionIsomorphism
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitneyCanonicalBlock_partition_twoIsomorphic
    (G : Network V E) (S A B : Finset E)
    (hu : A ∪ B = S) (hd : Disjoint A B)
    (hs : WhitneyBlockDecomposition G S)
    (ha : WhitneyBlockDecomposition G A)
    (hb : WhitneyBlockDecomposition G B)
    (f : (↥A ⊕ ↥B) ≃ ↥S)
    (hfA : ∀ e : ↥A, (f (Sum.inl e)).val = e.val)
    (hfB : ∀ e : ↥B, (f (Sum.inr e)).val = e.val) :
    WhitneyTwoIsomorphic
      (whitneyDisjointUnion (whitneyCanonicalBlockNetwork G A ha)
        (whitneyCanonicalBlockNetwork G B hb))
      (whitneyCanonicalBlockNetwork G S hs) f := by
  classical
  have hAS : A ⊆ S := by rw [← hu]; exact Finset.subset_union_left
  have hBS : B ⊆ S := by rw [← hu]; exact Finset.subset_union_right
  apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ _
    (whitneyCanonicalBlockPartitionVertexEquiv G S A B hu hd ha hb hAS hBS) f
  intro e
  cases e with
  | inl e =>
    have he : f (Sum.inl e) = (⟨e.val, hAS e.property⟩ : ↥S) :=
      Subtype.ext (hfA e)
    rw [he]
    exact Or.inl ⟨rfl, rfl⟩
  | inr e =>
    have he : f (Sum.inr e) = (⟨e.val, hBS e.property⟩ : ↥S) :=
      Subtype.ext (hfB e)
    rw [he]
    exact Or.inl ⟨rfl, rfl⟩

end WhitneyCanonicalBlockPartitionIsomorphism
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockInduction
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitneyCanonicalBlockNetwork_twoIsomorphic
    (G : Network V E) (S : Finset E)
    (h : WhitneyBlockDecomposition G S) :
    WhitneyTwoIsomorphic (whitneyCanonicalBlockNetwork G S h)
      (G.incidentSubnetwork S) (Equiv.refl (↥S)) := by
  classical
  induction h with
  | leaf S hS =>
    exact whitneyCanonicalBlock_leaf_twoIsomorphic G S hS _
  | split S A B T b hA hB hu hd hAl hBl hp hb hsep hw ha hc ihA ihB =>
    obtain ⟨f, hf, hfA, hfB⟩ := whitney_recursive_partition_twoIsomorphic
      G S A B hu hd hA hB T b (fun e => (hp e).1) hb
    have hcan := whitneyCanonicalBlock_partition_twoIsomorphic
      G S A B hu hd (WhitneyBlockDecomposition.split S A B T b hA hB hu hd hAl hBl hp hb hsep hw
          ha hc)
      ha hc f hfA hfB
    have hlocal := whitneyTwoIsomorphic_disjointUnion
      (whitneyCanonicalBlockNetwork G A ha) (whitneyCanonicalBlockNetwork G B hc)
      (G.incidentSubnetwork A) (G.incidentSubnetwork B)
      (Equiv.refl (↥A)) (Equiv.refl (↥B)) ihA ihB
    have hsum : Equiv.sumCongr (Equiv.refl (↥A)) (Equiv.refl (↥B)) =
        Equiv.refl (↥A ⊕ ↥B) := by
      ext e
      cases e <;> rfl
    rw [hsum] at hlocal
    have hcomp := whitneyTwoIsomorphic_trans
      (whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_symm hcan) hlocal) hf
    have heq : (f.symm.trans (Equiv.refl (↥A ⊕ ↥B))).trans f =
        Equiv.refl (↥S) := by
      ext e
      exact congrArg Subtype.val (f.apply_symm_apply e)
    rw [heq] at hcomp
    exact hcomp

end WhitneyCanonicalBlockInduction
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockGlobal
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The equivalence between the universal edge subtype and the whole edge type. -/
def whitneyUnivEdgeEquiv : (↥(Finset.univ : Finset E)) ≃ E where
  toFun e := e.val
  invFun e := ⟨e, Finset.mem_univ e⟩
  left_inv _e := Subtype.ext rfl
  right_inv _e := rfl

omit [DecidableEq E] in
theorem whitneyIncidentUniv_twoIsomorphic
    (G : Network V E) :
    WhitneyTwoIsomorphic (G.incidentSubnetwork Finset.univ) G
      (whitneyUnivEdgeEquiv (E := E)) := by
  classical
  let p : ↥(incidentVerticesFinset G Finset.univ) ≃ {v : V // ¬ whitneyIsolated G v} :=
    { toFun := fun v => ⟨v.val, by
        intro hi
        obtain ⟨e, _, he⟩ := (mem_incidentVerticesFinset G Finset.univ v.val).mp v.property
        exact he.elim (hi e).1 (hi e).2⟩
      invFun := fun v => ⟨v.val, by
        apply (mem_incidentVerticesFinset G Finset.univ v.val).mpr
        by_contra hn
        apply v.property
        intro e
        exact ⟨fun he => hn ⟨e, Finset.mem_univ e, Or.inl he⟩,
          fun he => hn ⟨e, Finset.mem_univ e, Or.inr he⟩⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hi : WhitneyTwoIsomorphic (G.incidentSubnetwork Finset.univ)
      (whitneyRemoveIsolated G) (whitneyUnivEdgeEquiv (E := E)) := by
    apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ _ p _
    intro e
    exact Or.inl ⟨Subtype.ext rfl, Subtype.ext rfl⟩
  have hr : WhitneyTwoIsomorphic G (whitneyRemoveIsolated G) (Equiv.refl E) := by
    exact whitneyEquivalent_representativeRemoveIsolated G
  have hc := whitneyTwoIsomorphic_trans hi (whitneyTwoIsomorphic_symm hr)
  simpa using hc

theorem whitneyCanonicalBlockNetwork_univ_twoIsomorphic
    (G : Network V E)
    (h : WhitneyBlockDecomposition G Finset.univ) :
    WhitneyTwoIsomorphic (whitneyCanonicalBlockNetwork G Finset.univ h)
      G (whitneyUnivEdgeEquiv (E := E)) := by
  simpa using whitneyTwoIsomorphic_trans
    (whitneyCanonicalBlockNetwork_twoIsomorphic G Finset.univ h)
    (whitneyIncidentUniv_twoIsomorphic G)

end WhitneyCanonicalBlockGlobal
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockTransport
variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Fintype W] [Fintype F]
    [DecidableEq F]

theorem whitneyEdgeBlock_map_eq
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (e : E) :
    (whitneyEdgeBlock G e).map f.toEmbedding = whitneyEdgeBlock H (f e) := by
  have hB := (graphicBlock_map_iff_of_matroid_equiv G H f hm
    (whitneyEdgeBlock G e)).mp (whitneyEdgeBlock_spec G e).1
  have he : f e ∈ (whitneyEdgeBlock G e).map f.toEmbedding :=
    Finset.mem_map.mpr ⟨e, (whitneyEdgeBlock_spec G e).2, rfl⟩
  exact (whitneyEdgeBlock_eq H (f e) _ hB he).symm

end WhitneyCanonicalBlockTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyBlockConfinementTransport
variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Fintype W] [Fintype F]
    [DecidableEq F]

theorem whitney_blockConfinement_map
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (S : Finset E)
    (hS : ∀ e ∈ S, whitneyEdgeBlock G e ⊆ S) :
    ∀ x ∈ S.map f.toEmbedding,
      whitneyEdgeBlock H x ⊆ S.map f.toEmbedding := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
  change whitneyEdgeBlock H (f e) ⊆ S.map f.toEmbedding
  rw [← whitneyEdgeBlock_map_eq G H f hm e]
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
  exact Finset.mem_map.mpr ⟨a, hS e he ha, rfl⟩

end WhitneyBlockConfinementTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyBlockConfinementCircuits
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_circuitConfinement_of_blockConfinement
    (G : Network V E) (S : Finset E)
    (hS : ∀ e ∈ S, whitneyEdgeBlock G e ⊆ S) :
    ∀ C : Set E, G.graphicMatroid.IsCircuit C →
      C ⊆ (S : Set E) ∨ C ⊆ (S : Set E)ᶜ := by
  classical
  intro C hC
  by_cases h : C ⊆ (S : Set E)ᶜ
  · exact Or.inr h
  · left
    have he : ∃ e ∈ C, e ∈ S := by
      by_contra hn
      apply h
      intro e heC heS
      exact hn ⟨e, heC, heS⟩
    obtain ⟨e, heC, heS⟩ := he
    have hB := (whitneyEdgeBlock_spec G e).1
    obtain ⟨b, hb⟩ := (G.isGraphicBlock_iff_componentSupport (whitneyEdgeBlock G e)).mp hB
    intro x hx
    have hes : e ∈ matroidComponentSupport G.graphicMatroid b := by
      rw [← hb]
      exact (whitneyEdgeBlock_spec G e).2
    have hex : SameMatroidComponent G.graphicMatroid
        ⟨e, hC.subset_ground heC⟩ ⟨x, hC.subset_ground hx⟩ :=
      Or.inr ⟨C, hC, heC, hx⟩
    have hbe := (mem_matroidComponentSupport_iff G.graphicMatroid b ⟨e,
        hC.subset_ground heC⟩).mp hes
    have hbx := sameMatroidComponent_trans G.graphicMatroid hbe hex
    have hxs := (mem_matroidComponentSupport_iff G.graphicMatroid b ⟨x,
        hC.subset_ground hx⟩).mpr hbx
    rw [← hb] at hxs
    exact hS e heS hxs

end WhitneyBlockConfinementCircuits
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyBlockDecompositionTransport
variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Fintype W] [Fintype F]
    [DecidableEq F]

omit [Fintype E] [Fintype F] in
theorem whitney_blockDecomposition_map [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (S : Finset E) (hS : S.Nonempty)
    (h : WhitneyBlockDecomposition G S) :
    WhitneyBlockDecomposition H (S.map f.toEmbedding) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have hn : (S.map f.toEmbedding).Nonempty := by
    obtain ⟨e, he⟩ := hS
    exact ⟨f e, Finset.mem_map.mpr ⟨e, he, rfl⟩⟩
  have hc := whitney_blockConfinement_map G H f hm S
    (fun e he => whitneyEdgeBlock_subset_of_decomposition G S h e he)
  exact whitney_blockDecomposition_exists H (S.map f.toEmbedding) hn
    (whitney_circuitConfinement_of_blockConfinement H (S.map f.toEmbedding) hc)

end WhitneyBlockDecompositionTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyInternalPartition
variable {E : Type*} [DecidableEq E]

/-- The edge equivalence for the internal partition of a block decomposition. -/
noncomputable def whitneyInternalPartitionEdgeEquiv
    (S A B : Finset E) (hu : A ∪ B = S) (hd : Disjoint A B) :
    (↥A ⊕ ↥B) ≃ ↥S := by
  classical
  have hAS : A ⊆ S := by rw [← hu]; exact Finset.subset_union_left
  have hBS : B ⊆ S := by rw [← hu]; exact Finset.subset_union_right
  exact (Equiv.sumCongr (whitneyNestedEdgeEquiv S A hAS)
    (whitneyNestedEdgeEquiv S B hBS)).trans
    (whitneyPartitionEdgeEquiv _ _ (whitneyNestedPartition_union S A B hu)
      (whitneyNestedPartition_disjoint S A B hd))

@[simp] theorem whitneyInternalPartitionEdgeEquiv_inl
    (S A B : Finset E) (hu : A ∪ B = S) (hd : Disjoint A B)
    (e : ↥A) :
    (whitneyInternalPartitionEdgeEquiv S A B hu hd (Sum.inl e)).val = e.val := by
  simp [whitneyInternalPartitionEdgeEquiv]

@[simp] theorem whitneyInternalPartitionEdgeEquiv_inr
    (S A B : Finset E) (hu : A ∪ B = S) (hd : Disjoint A B)
    (e : ↥B) :
    (whitneyInternalPartitionEdgeEquiv S A B hu hd (Sum.inr e)).val = e.val := by
  simp [whitneyInternalPartitionEdgeEquiv]

end WhitneyInternalPartition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyInternalPartitionTransport
variable {E F : Type*} [DecidableEq E] [DecidableEq F]

theorem whitneyInternalPartitionEdgeEquiv_natural
    (f : E ≃ F) (S A B : Finset E)
    (hu : A ∪ B = S) (hd : Disjoint A B)
    (huF : A.map f.toEmbedding ∪ B.map f.toEmbedding = S.map f.toEmbedding)
    (hdF : Disjoint (A.map f.toEmbedding) (B.map f.toEmbedding)) :
    (whitneyInternalPartitionEdgeEquiv S A B hu hd).trans
      (whitneyLocalEdgeEquiv f S) =
    (Equiv.sumCongr (whitneyLocalEdgeEquiv f A)
      (whitneyLocalEdgeEquiv f B)).trans
      (whitneyInternalPartitionEdgeEquiv (S.map f.toEmbedding)
        (A.map f.toEmbedding) (B.map f.toEmbedding) huF hdF) := by
  apply Equiv.ext
  intro e
  apply Subtype.ext
  cases e with
  | inl a =>
    simp [Equiv.trans_apply]
  | inr b =>
    simp [Equiv.trans_apply]

end WhitneyInternalPartitionTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCanonicalBlockRecomposition
variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Fintype W] [Fintype F]
    [DecidableEq F]

theorem whitneyCanonicalBlockNetwork_twoIsomorphic_of_local
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hl : ∀ A : Finset E, G.IsGraphicBlock A →
      WhitneyTwoIsomorphic (G.incidentSubnetwork A)
        (H.incidentSubnetwork (A.map f.toEmbedding)) (whitneyLocalEdgeEquiv f A))
    (S : Finset E) (hG : WhitneyBlockDecomposition G S)
    (hH : WhitneyBlockDecomposition H (S.map f.toEmbedding)) :
    WhitneyTwoIsomorphic (whitneyCanonicalBlockNetwork G S hG)
      (whitneyCanonicalBlockNetwork H (S.map f.toEmbedding) hH)
      (whitneyLocalEdgeEquiv f S) := by
  classical
  induction hG with
  | leaf S hS =>
    have hg := whitneyCanonicalBlock_leaf_twoIsomorphic G S hS (WhitneyBlockDecomposition.leaf S hS)
    have hh := whitneyCanonicalBlock_leaf_twoIsomorphic H (S.map f.toEmbedding)
      ((graphicBlock_map_iff_of_matroid_equiv G H f hm S).mp hS) hH
    simpa using whitneyTwoIsomorphic_trans
      (whitneyTwoIsomorphic_trans hg (hl S hS)) (whitneyTwoIsomorphic_symm hh)
  | split S A B T b hA hB hu hd hAl hBl hp hb hsep hw ha hc ihA ihB =>
    have haF := whitney_blockDecomposition_map G H f hm A hA ha
    have hbF := whitney_blockDecomposition_map G H f hm B hB hc
    have huF : A.map f.toEmbedding ∪ B.map f.toEmbedding = S.map f.toEmbedding := by
      rw [← Finset.map_union, hu]
    have hdF : Disjoint (A.map f.toEmbedding) (B.map f.toEmbedding) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, heb⟩ := Finset.mem_map.mp hy
      have hab : a = b := f.injective (hea.trans heb.symm)
      exact Finset.disjoint_left.mp hd ha (hab.symm ▸ hb)
    let p := whitneyInternalPartitionEdgeEquiv S A B hu hd
    let q := whitneyInternalPartitionEdgeEquiv (S.map f.toEmbedding)
      (A.map f.toEmbedding) (B.map f.toEmbedding) huF hdF
    have hg := whitneyCanonicalBlock_partition_twoIsomorphic G S A B hu hd
      (WhitneyBlockDecomposition.split S A B T b hA hB hu hd hAl hBl hp hb hsep hw ha hc)
      ha hc p (whitneyInternalPartitionEdgeEquiv_inl S A B hu hd)
      (whitneyInternalPartitionEdgeEquiv_inr S A B hu hd)
    have hh := whitneyCanonicalBlock_partition_twoIsomorphic H _ _ _ huF hdF
      hH haF hbF q (whitneyInternalPartitionEdgeEquiv_inl _ _ _ huF hdF)
      (whitneyInternalPartitionEdgeEquiv_inr _ _ _ huF hdF)
    have hl := whitneyTwoIsomorphic_disjointUnion
      (whitneyCanonicalBlockNetwork G A ha) (whitneyCanonicalBlockNetwork G B hc)
      (whitneyCanonicalBlockNetwork H _ haF) (whitneyCanonicalBlockNetwork H _ hbF)
      (whitneyLocalEdgeEquiv f A) (whitneyLocalEdgeEquiv f B)
      (ihA haF) (ihB hbF)
    have ht := whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_symm hg)
      (whitneyTwoIsomorphic_trans hl hh)
    have hn := whitneyInternalPartitionEdgeEquiv_natural f S A B hu hd huF hdF
    change p.trans (whitneyLocalEdgeEquiv f S) =
      (Equiv.sumCongr (whitneyLocalEdgeEquiv f A) (whitneyLocalEdgeEquiv f B)).trans q at hn
    rw [← hn] at ht
    have heq : p.symm.trans (p.trans (whitneyLocalEdgeEquiv f S)) = whitneyLocalEdgeEquiv f S := by
      apply Equiv.ext
      intro e
      change whitneyLocalEdgeEquiv f S (p (p.symm e)) = whitneyLocalEdgeEquiv f S e
      rw [p.apply_symm_apply]
    rw [heq] at ht
    exact ht

end WhitneyCanonicalBlockRecomposition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyGlobalBlockReduction
variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Fintype W] [Fintype F]
    [DecidableEq F]

omit [Fintype E] [Fintype F] in
theorem whitneyTwoIsomorphic_of_local_blocks [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hl : ∀ A : Finset E, G.IsGraphicBlock A →
      WhitneyTwoIsomorphic (G.incidentSubnetwork A)
        (H.incidentSubnetwork (A.map f.toEmbedding)) (whitneyLocalEdgeEquiv f A)) :
    WhitneyTwoIsomorphic G H f := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  by_cases hn : Nonempty E
  · have hG := whitney_blockDecomposition_univ G hn
    have hS : (Finset.univ : Finset E).Nonempty := by
      obtain ⟨e⟩ := hn
      exact ⟨e, Finset.mem_univ e⟩
    have hmap := whitney_blockDecomposition_map G H f hm Finset.univ hS hG
    have ht := whitneyCanonicalBlockNetwork_twoIsomorphic_of_local G H f hm hl Finset.univ hG hmap
    have hu : (Finset.univ : Finset E).map f.toEmbedding = (Finset.univ : Finset F) := by
      ext x
      simp
    have hlocal : WhitneyTwoIsomorphic (G.incidentSubnetwork Finset.univ)
        (H.incidentSubnetwork ((Finset.univ : Finset E).map f.toEmbedding))
        (whitneyLocalEdgeEquiv f Finset.univ) := by
      simpa using whitneyTwoIsomorphic_trans
        (whitneyTwoIsomorphic_trans
          (whitneyTwoIsomorphic_symm (whitneyCanonicalBlockNetwork_twoIsomorphic G Finset.univ
              hG)) ht)
        (whitneyCanonicalBlockNetwork_twoIsomorphic H _ hmap)
    let q : (↥((Finset.univ : Finset E).map f.toEmbedding)) ≃ F :=
      (Equiv.cast (congrArg (fun S : Finset F => ↥S) hu)).trans (whitneyUnivEdgeEquiv (E := F))
    have hq : WhitneyTwoIsomorphic
        (H.incidentSubnetwork ((Finset.univ : Finset E).map f.toEmbedding)) H q := by
      generalize (Finset.univ : Finset E).map f.toEmbedding = T at hu q ⊢
      subst T
      simpa [q] using whitneyIncidentUniv_twoIsomorphic H
    have hh := whitneyTwoIsomorphic_trans
      (whitneyTwoIsomorphic_symm (whitneyIncidentUniv_twoIsomorphic G))
      (whitneyTwoIsomorphic_trans hlocal hq)
    have heq : (whitneyUnivEdgeEquiv (E := E)).symm.trans
        ((whitneyLocalEdgeEquiv f Finset.univ).trans q) = f := by
      apply Equiv.ext
      intro e
      have hcast : ∀ (T : Finset F) (hT : T = Finset.univ) (x : ↥T),
          whitneyUnivEdgeEquiv (Equiv.cast (congrArg (fun S : Finset F => ↥S) hT) x) = x.val := by
        intro T hT x
        subst T
        rfl
      have hqval : ∀ x : ↥((Finset.univ : Finset E).map f.toEmbedding), q x = x.val := by
        intro x
        exact hcast _ hu x
      change q (whitneyLocalEdgeEquiv f Finset.univ ((whitneyUnivEdgeEquiv (E := E)).symm e)) = f e
      rw [hqval, whitneyLocalEdgeEquiv_val]
      rfl
    rw [heq] at hh
    exact hh
  · let : IsEmpty E := ⟨fun e => hn ⟨e⟩⟩
    let : IsEmpty F := ⟨fun x => hn ⟨f.symm x⟩⟩
    exact whitneyTwoIsomorphic_of_isEmpty_edges G H f

end WhitneyGlobalBlockReduction
end Theorie.Reseaux
