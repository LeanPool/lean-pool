/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.GroupTheory.Perm.ClosureSwap
public import LeanPool.WhitneyTwoIsomorphism.Matroides.WhitneyBlockCycles
public import LeanPool.WhitneyTwoIsomorphism.Matroides.GraphicMatroidReconstruction

/-!
# Whitney circuit permutations

Circuit geometry, adjacent transpositions, realizable permutations,
and alignment of circuit partitions under Whitney 2-isomorphism.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyCircuitGeometry
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_circuit_vertex_card_eq
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v) :
    Fintype.card V = Fintype.card E := by
  classical
  have hc : MatroidCircuitConnected G.graphicMatroid := by
    intro e f
    exact Or.inr ⟨Set.univ, hC, Set.mem_univ _, Set.mem_univ _⟩
  obtain ⟨e, he⟩ := hC.nonempty
  have hr := whitney_connected_rank_univ G e
    (G.reaches_all_of_graphicMatroid_connected hi hc)
  have h := hC.eRk_add_one_eq
  rw [Matroid.eRk_univ_eq, G.graphicMatroid_eRank] at h
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at h
  have hN : G.edgeRank Finset.univ + 1 = Fintype.card E := by
    exact_mod_cast h
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨G.tail e⟩
  rw [hr] at hN
  omega

theorem whitney_circuit_noPendant
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hn : ∃ e f : E, e ≠ f) :
    NoPendantVertices G := by
  have hc : MatroidCircuitConnected G.graphicMatroid := by
    intro e f
    exact Or.inr ⟨Set.univ, hC, Set.mem_univ _, Set.mem_univ _⟩
  have hl := G.loopless_bridgeless_of_graphicMatroid_connected hc hn
  exact G.noPendantVertices_of_loopless_bridgeless hl.1 hl.2

end WhitneyCircuitGeometry
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyCircuitDegrees
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_circuit_restrictedDegree_two
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hn : ∃ e f : E, e ≠ f) (v : V) :
    restrictedDegree G Finset.univ v = 2 := by
  classical
  have hp := whitney_circuit_noPendant G hC hn
  have hcard := whitney_circuit_vertex_card_eq G hC hi
  have hmin (w : V) : 2 ≤ restrictedDegree G Finset.univ w := by
    obtain ⟨e, he⟩ := hi w
    have hpos : 0 < restrictedDegree G Finset.univ w := by
      unfold restrictedDegree
      have hs : 0 < ((if G.tail e = w then 1 else 0) +
          (if G.head e = w then 1 else 0) : ℕ) := by
        rcases he with h | h <;> simp [h]
      exact lt_of_lt_of_le hs (Finset.single_le_sum
        (f := fun i : E => ((if G.tail i = w then 1 else 0) +
          (if G.head i = w then 1 else 0) : ℕ))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ e))
    have hne : restrictedDegree G Finset.univ w ≠ 1 := by
      intro h
      apply hp w
      rw [← restrictedDegree_full_eq_indexedDegree, h]
      norm_num
    omega
  have hsum := sum_restrictedDegree G (Finset.univ : Finset E)
  rw [Finset.card_univ, ← hcard] at hsum
  have hrest : (∑ w ∈ (Finset.univ : Finset V).erase v, 2) ≤
      ∑ w ∈ (Finset.univ : Finset V).erase v, restrictedDegree G Finset.univ w :=
    Finset.sum_le_sum (fun w _ => hmin w)
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset V))
    (fun w => restrictedDegree G Finset.univ w) (Finset.mem_univ v)
  rw [hsum] at he
  have hcount : (∑ w ∈ (Finset.univ : Finset V).erase v, (2 : ℕ)) =
      (Fintype.card V - 1) * 2 := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_erase_of_mem
      (Finset.mem_univ v), Finset.card_univ]
  rw [hcount] at hrest
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hm := hmin v
  omega

end WhitneyCircuitDegrees
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyCircuitIncidences
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_circuit_incident_pair [Finite E]
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hn : ∃ e f : E, e ≠ f) (v : V) (e : E)
    (he : G.tail e = v ∨ G.head e = v) :
    ∃ f : E, f ≠ e ∧ (G.tail f = v ∨ G.head f = v) ∧
      ∀ g : E, (G.tail g = v ∨ G.head g = v) → g = e ∨ g = f := by
  classical
  let := Fintype.ofFinite E
  have hc : MatroidCircuitConnected G.graphicMatroid := by
    intro x y
    exact Or.inr ⟨Set.univ, hC, Set.mem_univ _, Set.mem_univ _⟩
  have hl := (G.loopless_bridgeless_of_graphicMatroid_connected hc hn).1
  let S : Finset E := Finset.univ.filter (fun g => G.tail g = v ∨ G.head g = v)
  have hm (g : E) : g ∈ S ↔ G.tail g = v ∨ G.head g = v := by
    simp [S]
  have hd := whitney_circuit_restrictedDegree_two G hC hi hn v
  have hs : S.card = 2 := by
    have hsum : restrictedDegree G Finset.univ v = S.card := by
      unfold restrictedDegree
      dsimp only [S]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      by_cases ht : G.tail g = v <;> by_cases hh : G.head g = v
      · exact False.elim (hl g (ht.trans hh.symm))
      · simp [ht, hh]
      · simp [ht, hh]
      · simp [ht, hh]
    omega
  have hes : e ∈ S := (hm e).mpr he
  have hr : (S.erase e).card = 1 := by
    rw [Finset.card_erase_of_mem hes, hs]
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hr
  have hfs : f ∈ S.erase e := by simp [hf]
  refine ⟨f, (Finset.mem_erase.mp hfs).1,
    (hm f).mp (Finset.mem_of_mem_erase hfs), ?_⟩
  intro g hg
  by_cases hge : g = e
  · exact Or.inl hge
  · right
    have hgs : g ∈ S.erase e := Finset.mem_erase.mpr ⟨hge, (hm g).mpr hg⟩
    simpa [hf] using hgs

end WhitneyCircuitIncidences
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyCircuitAdjacentPair
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_circuit_adjacent_pair_distinct
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hcard : 3 ≤ Fintype.card E)
    (e f : E) (hef : e ≠ f)
    (a b c : V)
    (he : (G.tail e = a ∧ G.head e = b) ∨
      (G.tail e = b ∧ G.head e = a))
    (hf : (G.tail f = b ∧ G.head f = c) ∨
      (G.tail f = c ∧ G.head f = b)) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  classical
  have hc : MatroidCircuitConnected G.graphicMatroid := by
    intro x y
    exact Or.inr ⟨Set.univ, hC, Set.mem_univ _, Set.mem_univ _⟩
  have hl := (G.loopless_bridgeless_of_graphicMatroid_connected hc ⟨e, f, hef⟩).1
  have hab : a ≠ b := by
    intro h
    apply hl e
    rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, h]
  have hbc : b ≠ c := by
    intro h
    apply hl f
    rcases hf with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, h]
  refine ⟨hab, hbc, ?_⟩
  intro hac
  have hS : ({e, f} : Finset E) ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    intro h
    have hh := congrArg Finset.card h
    simp [hef] at hh
    omega
  have hSS : (({e, f} : Finset E) : Set E) ⊂ (Set.univ : Set E) := by
    rw [← Finset.coe_univ, Finset.coe_ssubset]
    exact hS
  have hind := hC.ssubset_indep hSS
  have hdep : ¬ G.graphicMatroid.Indep (({e, f} : Finset E) : Set E) := by
    have hpar : (G.tail f = G.tail e ∧ G.head f = G.head e) ∨
        (G.tail f = G.head e ∧ G.head f = G.tail e) := by
      rcases he with ⟨het, heh⟩ | ⟨het, heh⟩ <;>
        rcases hf with ⟨hft, hfh⟩ | ⟨hft, hfh⟩ <;>
        simp [het, heh, hft, hfh, hac]
    have hh := D1_parallel_circuit G e f hef.symm (hl e) hpar
    exact ((G.graphicMatroid_isCircuit_iff {e, f}).mpr hh).not_indep
  exact hdep hind

end WhitneyCircuitAdjacentPair
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyCircuitPairBoundary
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_circuit_adjacent_pair_boundary
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hcard : 3 ≤ Fintype.card E)
    (e f : E) (hef : e ≠ f) (a b c : V)
    (he : (G.tail e = a ∧ G.head e = b) ∨
      (G.tail e = b ∧ G.head e = a))
    (hf : (G.tail f = b ∧ G.head f = c) ∨
      (G.tail f = c ∧ G.head f = b)) :
    G.edgePartBoundary ({e, f} : Set E) = ({a, c} : Set V) := by
  classical
  obtain ⟨hab, hbc, hac⟩ : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
    whitney_circuit_adjacent_pair_distinct G hC hcard e f hef a b c he hf
  have hn : ∃ x y : E, x ≠ y := ⟨e, f, hef⟩
  have heb : G.tail e = b ∨ G.head e = b := by
    exact he.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  have hfb : G.tail f = b ∨ G.head f = b := by
    exact hf.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have hea : G.tail e = a ∨ G.head e = a := by
    exact he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have hfc : G.tail f = c ∨ G.head f = c := by
    exact hf.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  obtain ⟨g, hge, hg, hu⟩ := whitney_circuit_incident_pair G hC hi hn b e heb
  have hfg : f = g := (hu f hfb).resolve_left hef.symm
  have hmid (x : E) (hx : G.tail x = b ∨ G.head x = b) :
      x = e ∨ x = f := by
    rw [hfg]
    exact hu x hx
  obtain ⟨x, hxe, hx, _⟩ := whitney_circuit_incident_pair G hC hi hn a e hea
  have hxf : x ≠ f := by
    intro h
    subst x
    rcases hf with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
      rcases hx with hx | hx <;> simp_all
  obtain ⟨y, hyf, hy, _⟩ := whitney_circuit_incident_pair G hC hi hn c f hfc
  have hye : y ≠ e := by
    intro h
    subst y
    rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
      rcases hy with hy | hy <;> simp_all
  ext v
  simp only [Network.edgePartBoundary, Network.edgePartVertices, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff]
  constructor
  · rintro ⟨⟨z, hz, hzv⟩, ⟨w, hw, hwv⟩⟩
    have hv : v = a ∨ v = b ∨ v = c := by
      rcases hz with rfl | rfl
      · rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
          rcases hzv with hv | hv <;> aesop
      · rcases hf with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
          rcases hzv with hv | hv <;> aesop
    rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (hw (hmid w hwv))
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨e, Or.inl rfl, hea⟩, ⟨x, fun h => h.elim hxe hxf, hx⟩⟩
    · exact ⟨⟨f, Or.inr rfl, hfc⟩, ⟨y, fun h => h.elim hye hyf, hy⟩⟩

end WhitneyCircuitPairBoundary
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionGlue
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The vertex equivalence that compares the glued networks of two partition constructions. -/
noncomputable def whitneyPartitionGlueVertexEquiv
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (a b : ↥(incidentVerticesFinset G A))
    (c d : ↥(incidentVerticesFinset G B))
    (hac : a.val = c.val) (hbd : b.val = d.val)
    (hb : (incidentVerticesFinset G A : Set V) ∩
      (incidentVerticesFinset G B : Set V) = ({a.val, b.val} : Set V)) :
    WhitneyGluedVertices (A := ↥(incidentVerticesFinset G A)) c d ≃ V := by
  classical
  let p : WhitneyGluedVertices (A := ↥(incidentVerticesFinset G A)) c d → V :=
    Sum.elim Subtype.val (fun x => x.val.val)
  apply Equiv.ofBijective p
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext h)
      | inr y =>
        exfalso
        have hv : x.val ∈ (incidentVerticesFinset G A : Set V) ∩
            (incidentVerticesFinset G B : Set V) := by
          refine ⟨x.property, ?_⟩
          change x.val = y.val.val at h
          rw [h]
          exact y.val.property
        rw [hb] at hv
        rcases hv with hv | hv
        · exact y.property.1 (Subtype.ext (h.symm.trans (hv.trans hac)))
        · exact y.property.2 (Subtype.ext (h.symm.trans (hv.trans hbd)))
    | inr x =>
      cases y with
      | inl y =>
        exfalso
        have hv : y.val ∈ (incidentVerticesFinset G A : Set V) ∩
            (incidentVerticesFinset G B : Set V) := by
          refine ⟨y.property, ?_⟩
          change x.val.val = y.val at h
          rw [← h]
          exact x.val.property
        rw [hb] at hv
        rcases hv with hv | hv
        · exact x.property.1 (Subtype.ext (h.trans (hv.trans hac)))
        · exact x.property.2 (Subtype.ext (h.trans (hv.trans hbd)))
      | inr y => exact congrArg Sum.inr (Subtype.ext (Subtype.ext h))
  · intro v
    by_cases hvA : v ∈ incidentVerticesFinset G A
    · exact ⟨Sum.inl ⟨v, hvA⟩, rfl⟩
    · obtain ⟨e, he⟩ := hi v
      have heU : e ∈ A ∪ B := by rw [hu]; exact Finset.mem_univ e
      have heB : e ∈ B := (Finset.mem_union.mp heU).resolve_left
        (fun h => hvA ((mem_incidentVerticesFinset G A v).mpr ⟨e, h, he⟩))
      have hvB := (mem_incidentVerticesFinset G B v).mpr ⟨e, heB, he⟩
      let x : ↥(incidentVerticesFinset G B) := ⟨v, hvB⟩
      have hxc : x ≠ c := by
        intro h
        apply hvA
        have hh : v = a.val := (congrArg Subtype.val h).trans hac.symm
        rw [hh]
        exact a.property
      have hxd : x ≠ d := by
        intro h
        apply hvA
        have hh : v = b.val := (congrArg Subtype.val h).trans hbd.symm
        rw [hh]
        exact b.property
      exact ⟨Sum.inr ⟨x, hxc, hxd⟩, rfl⟩

end WhitneyPartitionGlue
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionGlueRecomposition
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem whitney_partition_glue_twoIsomorphic
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (a b : ↥(incidentVerticesFinset G A))
    (c d : ↥(incidentVerticesFinset G B))
    (hac : a.val = c.val) (hbd : b.val = d.val)
    (hb : (incidentVerticesFinset G A : Set V) ∩
      (incidentVerticesFinset G B : Set V) = ({a.val, b.val} : Set V)) :
    WhitneyTwoIsomorphic
      (whitneyGlue (G.incidentSubnetwork A) (G.incidentSubnetwork B) a b c d)
      G (whitneyPartitionEdgeEquiv A B hu hd) := by
  let p := whitneyPartitionGlueVertexEquiv G A B hu hi a b c d hac hbd hb
  have hp (x : ↥(incidentVerticesFinset G B)) :
      p (whitneyGlueRight a b c d x) = x.val := by
    change Sum.elim Subtype.val (fun y => y.val.val)
      (whitneyGlueRight a b c d x) = x.val
    unfold whitneyGlueRight
    split
    · rename_i h
      exact hac.trans (congrArg Subtype.val h).symm
    · split
      · rename_i h
        exact hbd.trans (congrArg Subtype.val h).symm
      · rfl
  apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ G p
    (whitneyPartitionEdgeEquiv A B hu hd)
  intro e
  cases e with
  | inl e =>
    exact Or.inl ⟨rfl, rfl⟩
  | inr e =>
    exact Or.inl ⟨hp ((G.incidentSubnetwork B).tail e),
      hp ((G.incidentSubnetwork B).head e)⟩

end WhitneyPartitionGlueRecomposition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyAdjacentTransposition
variable {V E : Type*} [DecidableEq E] [DecidableEq V]

theorem whitney_adjacent_pair_swap_incidence
    (G : Network V E) (e f : E) (hef : e ≠ f)
    (a b c : V) (hab : a ≠ b) (hbc : b ≠ c)
    (he : (G.tail e = a ∧ G.head e = b) ∨
      (G.tail e = b ∧ G.head e = a))
    (hf : (G.tail f = b ∧ G.head f = c) ∨
      (G.tail f = c ∧ G.head f = b))
    (x : E) (hx : x = e ∨ x = f) :
    ((Equiv.swap a c (G.tail x) = G.tail (Equiv.swap e f x) ∧
      Equiv.swap a c (G.head x) = G.head (Equiv.swap e f x)) ∨
     (Equiv.swap a c (G.tail x) = G.head (Equiv.swap e f x) ∧
      Equiv.swap a c (G.head x) = G.tail (Equiv.swap e f x))) := by
  classical
  have hba : b ≠ a := hab.symm
  have hsa : Equiv.swap a c a = c := Equiv.swap_apply_left a c
  have hsc : Equiv.swap a c c = a := Equiv.swap_apply_right a c
  have hsb : Equiv.swap a c b = b := Equiv.swap_apply_of_ne_of_ne hba hbc
  rcases hx with rfl | rfl
  · rw [Equiv.swap_apply_left]
    rcases he with ⟨het, heh⟩ | ⟨het, heh⟩ <;>
      rcases hf with ⟨hft, hfh⟩ | ⟨hft, hfh⟩ <;>
      rw [het, heh, hft, hfh]
    · exact Or.inr ⟨hsa, hsb⟩
    · exact Or.inl ⟨hsa, hsb⟩
    · exact Or.inl ⟨hsb, hsa⟩
    · exact Or.inr ⟨hsb, hsa⟩
  · rw [Equiv.swap_apply_right]
    rcases he with ⟨het, heh⟩ | ⟨het, heh⟩ <;>
      rcases hf with ⟨hft, hfh⟩ | ⟨hft, hfh⟩ <;>
      rw [het, heh, hft, hfh]
    · exact Or.inr ⟨hsb, hsc⟩
    · exact Or.inl ⟨hsc, hsb⟩
    · exact Or.inl ⟨hsb, hsc⟩
    · exact Or.inr ⟨hsc, hsb⟩

end WhitneyAdjacentTransposition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionContactExtraction
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_partition_contacts
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (a b : V) (hab : a ≠ b)
    (hb : G.edgePartBoundary (A : Set E) = ({a, b} : Set V)) :
    ∃ (x y : ↥(incidentVerticesFinset G A))
      (z w : ↥(incidentVerticesFinset G B)),
      x.val = a ∧ y.val = b ∧ z.val = a ∧ w.val = b ∧
      x ≠ y ∧ z ≠ w ∧
      (incidentVerticesFinset G A : Set V) ∩
        (incidentVerticesFinset G B : Set V) = ({x.val, y.val} : Set V) := by
  have hI : (incidentVerticesFinset G A : Set V) ∩
      (incidentVerticesFinset G B : Set V) = ({a, b} : Set V) :=
    (whitney_partition_boundary_eq_inter G A B hu hd).symm.trans hb
  have haI : a ∈ (incidentVerticesFinset G A : Set V) ∩
      (incidentVerticesFinset G B : Set V) := by
    rw [hI]
    exact Or.inl rfl
  have hbI : b ∈ (incidentVerticesFinset G A : Set V) ∩
      (incidentVerticesFinset G B : Set V) := by
    rw [hI]
    exact Or.inr rfl
  refine ⟨⟨a, haI.1⟩, ⟨b, hbI.1⟩, ⟨a, haI.2⟩, ⟨b, hbI.2⟩,
    rfl, rfl, rfl, rfl, ?_, ?_, hI⟩
  · intro h
    exact hab (congrArg Subtype.val h)
  · intro h
    exact hab (congrArg Subtype.val h)

end WhitneyPartitionContactExtraction
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyGlueAdjacentSwap
variable {V W E F : Type*} [Fintype V] [Fintype W]
variable [DecidableEq V] [DecidableEq W] [DecidableEq E]

omit [DecidableEq V] in
theorem whitney_glue_adjacent_swap
    (P : Network V E) (Q : Network W F)
    (e f : E) (hef : e ≠ f) (hE : ∀ x : E, x = e ∨ x = f)
    (a b c : V) (hab : a ≠ b) (hbc : b ≠ c)
    (d k : W)
    (he : (P.tail e = a ∧ P.head e = b) ∨
      (P.tail e = b ∧ P.head e = a))
    (hf : (P.tail f = b ∧ P.head f = c) ∨
      (P.tail f = c ∧ P.head f = b)) :
    WhitneyTwoIsomorphic (whitneyGlue P Q c a d k)
      (whitneyGlue P Q a c d k)
      (Equiv.sumCongr (Equiv.swap e f) (Equiv.refl F)) := by
  classical
  let p : WhitneyGluedVertices (A := V) d k ≃
      WhitneyGluedVertices (A := V) d k :=
    Equiv.sumCongr (Equiv.swap a c) (Equiv.refl _)
  have hp (x : W) :
      p (whitneyGlueRight c a d k x) = whitneyGlueRight a c d k x := by
    unfold whitneyGlueRight
    split
    · change Sum.inl (Equiv.swap a c c) = Sum.inl a
      rw [Equiv.swap_apply_right]
    · split
      · change Sum.inl (Equiv.swap a c a) = Sum.inl c
        rw [Equiv.swap_apply_left]
      · rfl
  apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ _ p
    (Equiv.sumCongr (Equiv.swap e f) (Equiv.refl F))
  intro x
  cases x with
  | inl x =>
    obtain h | h := whitney_adjacent_pair_swap_incidence P e f hef a b c hab hbc he hf x (hE x)
    · exact Or.inl ⟨congrArg Sum.inl h.1, congrArg Sum.inl h.2⟩
    · exact Or.inr ⟨congrArg Sum.inl h.1, congrArg Sum.inl h.2⟩
  | inr x => exact Or.inl ⟨hp (Q.tail x), hp (Q.head x)⟩

end WhitneyGlueAdjacentSwap
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionSwapTransport
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem whitney_partition_swap_transport
    (A B : Finset E) (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (e f : ↥A) (hef : e ≠ f) :
    (Equiv.sumCongr (Equiv.swap e f) (Equiv.refl (↥B))).trans
      (whitneyPartitionEdgeEquiv A B hu hd) =
    (whitneyPartitionEdgeEquiv A B hu hd).trans
      (Equiv.swap e.val f.val) := by
  have hv : e.val ≠ f.val := fun h => hef (Subtype.ext h)
  ext x
  cases x with
  | inl x =>
    change (Equiv.swap e f x).val = Equiv.swap e.val f.val x.val
    by_cases hxe : x = e
    · subst x
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hxf : x = f
      · subst x
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hxe hxf,
          Equiv.swap_apply_of_ne_of_ne
            (fun h => hxe (Subtype.ext h)) (fun h => hxf (Subtype.ext h))]
  | inr x =>
    change x.val = Equiv.swap e.val f.val x.val
    have hxe : x.val ≠ e.val := by
      intro h
      exact (Finset.disjoint_left.mp hd) e.property (h ▸ x.property)
    have hxf : x.val ≠ f.val := by
      intro h
      exact (Finset.disjoint_left.mp hd) f.property (h ▸ x.property)
    exact (Equiv.swap_apply_of_ne_of_ne hxe hxf).symm

end WhitneyPartitionSwapTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyGlueSwapComposition
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [DecidableEq E] [Fintype E]
    [Fintype F] [DecidableEq F]

omit [DecidableEq F] [DecidableEq V] [Fintype E] [Fintype F] in
theorem whitney_glue_swap_twoIsomorphic [Finite E] [Finite F]
    (P : Network V E) (Q : Network W F)
    (e f : E) (hef : e ≠ f) (hE : ∀ x : E, x = e ∨ x = f)
    (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (d k : W) (hdk : d ≠ k)
    (he : (P.tail e = a ∧ P.head e = b) ∨
      (P.tail e = b ∧ P.head e = a))
    (hf : (P.tail f = b ∧ P.head f = c) ∨
      (P.tail f = c ∧ P.head f = b)) :
    WhitneyTwoIsomorphic (whitneyGlue P Q a c d k)
      (whitneyGlue P Q a c d k)
      (Equiv.sumCongr (Equiv.swap e f) (Equiv.refl F)) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have ht : WhitneyTwoIsomorphic (whitneyGlue P Q a c d k)
      (whitneyGlue P Q c a d k) (Equiv.refl (E ⊕ F)) := by
    unfold WhitneyTwoIsomorphic
    rw [whitneyReindex_refl]
    apply (whitneyEquivalent_auxUniverse_iff.{0, v, v, 0} _ _).mp
    exact whitneyEquivalent_representativeTwist P Q a c d k hac hdk (Equiv.refl (E ⊕ F))
  have hs := whitney_glue_adjacent_swap P Q e f hef hE a b c hab hbc d k he hf
  simpa only [Equiv.refl_trans] using whitneyTwoIsomorphic_trans ht hs

end WhitneyGlueSwapComposition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionSwapLift
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem whitney_partition_swap_twoIsomorphic
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (a b : ↥(incidentVerticesFinset G A))
    (c d : ↥(incidentVerticesFinset G B))
    (hac : a.val = c.val) (hbd : b.val = d.val)
    (hb : (incidentVerticesFinset G A : Set V) ∩
      (incidentVerticesFinset G B : Set V) = ({a.val, b.val} : Set V))
    (e f : ↥A) (hef : e ≠ f)
    (hs : WhitneyTwoIsomorphic
      (whitneyGlue (G.incidentSubnetwork A) (G.incidentSubnetwork B) a b c d)
      (whitneyGlue (G.incidentSubnetwork A) (G.incidentSubnetwork B) a b c d)
      (Equiv.sumCongr (Equiv.swap e f) (Equiv.refl (↥B)))) :
    WhitneyTwoIsomorphic G G (Equiv.swap e.val f.val) := by
  have hg := whitney_partition_glue_twoIsomorphic G A B hu hd hi a b c d hac hbd hb
  have ht := whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_symm hg)
    (whitneyTwoIsomorphic_trans hs hg)
  rw [whitney_partition_swap_transport A B hu hd e f hef] at ht
  simpa only [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans] using ht

end WhitneyPartitionSwapLift
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCircuitAdjacentSwap
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_circuit_adjacent_swap_twoIsomorphic
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hcard : 3 ≤ Fintype.card E)
    (e f : E) (hef : e ≠ f) (a b c : V)
    (he : (G.tail e = a ∧ G.head e = b) ∨
      (G.tail e = b ∧ G.head e = a))
    (hf : (G.tail f = b ∧ G.head f = c) ∨
      (G.tail f = c ∧ G.head f = b)) :
    WhitneyTwoIsomorphic G G (Equiv.swap e f) := by
  classical
  obtain ⟨hab, hbc, hac⟩ := whitney_circuit_adjacent_pair_distinct G hC hcard e f hef a b c he hf
  let A : Finset E := {e, f}
  let B : Finset E := Finset.univ \ A
  have hu : A ∪ B = Finset.univ := by ext x; simp [B]
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 hx
  have hb : G.edgePartBoundary (A : Set E) = ({a, c} : Set V) := by
    have h := whitney_circuit_adjacent_pair_boundary G hC hi hcard e f hef a b c he hf
    simpa [A] using h
  obtain ⟨x, y, z, w, hx, hy, hz, hw, hxy, hzw, hI⟩ :=
    whitney_partition_contacts G A B hu hd a c hac hb
  let eA : ↥A := ⟨e, by simp [A]⟩
  let fA : ↥A := ⟨f, by simp [A]⟩
  have hefA : eA ≠ fA := fun h => hef (congrArg Subtype.val h)
  have hEA (g : ↥A) : g = eA ∨ g = fA := by
    have hg : g.val = e ∨ g.val = f := by
      have h : g.val ∈ ({e, f} : Finset E) := g.property
      exact Finset.mem_insert.mp h |>.imp_right Finset.mem_singleton.mp
    exact hg.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))
  have hbA : b ∈ incidentVerticesFinset G A := by
    apply (mem_incidentVerticesFinset G A b).mpr
    exact ⟨e, eA.property, he.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩
  let m : ↥(incidentVerticesFinset G A) := ⟨b, hbA⟩
  have hxm : x ≠ m := fun h => hab (hx.symm.trans (congrArg Subtype.val h))
  have hmy : m ≠ y := fun h => hbc ((congrArg Subtype.val h).trans hy)
  have heA : ((G.incidentSubnetwork A).tail eA = x ∧ (G.incidentSubnetwork A).head eA = m) ∨
      ((G.incidentSubnetwork A).tail eA = m ∧ (G.incidentSubnetwork A).head eA = x) := by
    rcases he with h | h
    · exact Or.inl ⟨Subtype.ext (h.1.trans hx.symm), Subtype.ext h.2⟩
    · exact Or.inr ⟨Subtype.ext h.1, Subtype.ext (h.2.trans hx.symm)⟩
  have hfA : ((G.incidentSubnetwork A).tail fA = m ∧ (G.incidentSubnetwork A).head fA = y) ∨
      ((G.incidentSubnetwork A).tail fA = y ∧ (G.incidentSubnetwork A).head fA = m) := by
    rcases hf with h | h
    · exact Or.inl ⟨Subtype.ext h.1, Subtype.ext (h.2.trans hy.symm)⟩
    · exact Or.inr ⟨Subtype.ext (h.1.trans hy.symm), Subtype.ext h.2⟩
  have hs := whitney_glue_swap_twoIsomorphic (G.incidentSubnetwork A)
    (G.incidentSubnetwork B) eA fA hefA hEA x m y hxm hmy hxy z w hzw heA hfA
  exact whitney_partition_swap_twoIsomorphic G A B hu hd hi x y z w
    (hx.trans hz.symm) (hy.trans hw.symm) hI eA fA hefA hs

end WhitneyCircuitAdjacentSwap
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyRealizablePermutations
variable {V E : Type*} [Fintype V]

/-- The submonoid of edge permutations realized by Whitney transformations. -/
def whitneyRealizablePermutations (G : Network V E) : Submonoid (Equiv.Perm E) where
  carrier := {p | WhitneyTwoIsomorphic G G p}
  one_mem' := by
    exact whitneyTwoIsomorphic_refl G
  mul_mem' := by
    intro p q hp hq
    exact whitneyTwoIsomorphic_trans hq hp

end WhitneyRealizablePermutations
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPermutationGeneration
variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem whitney_swap_twoIsomorphic_trans (G : Network V E) (a b c : E)
    (hab : WhitneyTwoIsomorphic G G (Equiv.swap a b))
    (hbc : WhitneyTwoIsomorphic G G (Equiv.swap b c)) :
    WhitneyTwoIsomorphic G G (Equiv.swap a c) := by
  exact SubmonoidClass.swap_mem_trans (whitneyRealizablePermutations G) hab hbc

theorem whitney_perm_twoIsomorphic_of_swaps [Finite E]
    (G : Network V E)
    (hs : ∀ a b : E, a ≠ b → WhitneyTwoIsomorphic G G (Equiv.swap a b))
    (p : Equiv.Perm E) : WhitneyTwoIsomorphic G G p := by
  let := Fintype.ofFinite E
  let M := whitneyRealizablePermutations G
  change p ∈ M
  refine Equiv.Perm.swap_induction_on (motive := fun q => q ∈ M) p ?_ ?_
  · exact M.one_mem
  · intro q a b hab hq
    exact M.mul_mem (hs a b hab) hq

end WhitneyPermutationGeneration
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCircuitIncidentSwap
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_circuit_incident_swap_twoIsomorphic
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hcard : 3 ≤ Fintype.card E)
    (e f : E) (v : V)
    (he : G.tail e = v ∨ G.head e = v)
    (hf : G.tail f = v ∨ G.head f = v) :
    WhitneyTwoIsomorphic G G (Equiv.swap e f) := by
  by_cases hef : e = f
  · subst f
    simpa only [Equiv.swap_self] using whitneyTwoIsomorphic_refl G
  · rcases he with he | he <;> rcases hf with hf | hf
    · exact whitney_circuit_adjacent_swap_twoIsomorphic G hC hi hcard e f hef
        (G.head e) v (G.head f) (Or.inr ⟨he, rfl⟩) (Or.inl ⟨hf, rfl⟩)
    · exact whitney_circuit_adjacent_swap_twoIsomorphic G hC hi hcard e f hef
        (G.head e) v (G.tail f) (Or.inr ⟨he, rfl⟩) (Or.inr ⟨rfl, hf⟩)
    · exact whitney_circuit_adjacent_swap_twoIsomorphic G hC hi hcard e f hef
        (G.tail e) v (G.head f) (Or.inl ⟨rfl, he⟩) (Or.inl ⟨hf, rfl⟩)
    · exact whitney_circuit_adjacent_swap_twoIsomorphic G hC hi hcard e f hef
        (G.tail e) v (G.tail f) (Or.inl ⟨rfl, he⟩) (Or.inr ⟨rfl, hf⟩)

end WhitneyCircuitIncidentSwap
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCircuitPermutations
open Theorie.Matroides
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_circuit_swap_twoIsomorphic
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hcard : 3 ≤ Fintype.card E)
    (hc : ∀ u v : V, G.Reaches u v)
    (e f : E) : WhitneyTwoIsomorphic G G (Equiv.swap e f) := by
  have hstep (v : V) (g k : E)
      (hg : G.tail g = v ∨ G.head g = v)
      (hk : G.tail k = v ∨ G.head k = v) :=
    whitney_circuit_incident_swap_twoIsomorphic G hC hi hcard g k v hg hk
  have hp : ∀ v : V, G.Reaches (G.tail e) v →
      ∀ g : E, (G.tail g = v ∨ G.head g = v) →
        WhitneyTwoIsomorphic G G (Equiv.swap e g) := by
    intro v hv
    change Relation.ReflTransGen G.Adj (G.tail e) v at hv
    induction hv with
    | refl =>
      intro g hg
      exact hstep (G.tail e) e g (Or.inl rfl) hg
    | tail huv hadj ih =>
      rename_i u v
      intro g hg
      change G.Step u v ∨ G.Step v u at hadj
      obtain ⟨k, hku, hkv⟩ | ⟨k, hkv, hku⟩ := hadj
      · exact whitney_swap_twoIsomorphic_trans G e k g
          (ih k (Or.inl hku)) (hstep v k g (Or.inr hkv) hg)
      · exact whitney_swap_twoIsomorphic_trans G e k g
          (ih k (Or.inr hku)) (hstep v k g (Or.inl hkv) hg)
  exact hp (G.tail f) (hc (G.tail e) (G.tail f)) f (Or.inl rfl)

theorem whitney_circuit_perm_twoIsomorphic
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hcard : 3 ≤ Fintype.card E)
    (hc : ∀ u v : V, G.Reaches u v)
    (p : Equiv.Perm E) : WhitneyTwoIsomorphic G G p := by
  exact whitney_perm_twoIsomorphic_of_swaps G
    (fun e f _ => whitney_circuit_swap_twoIsomorphic G hC hi hcard hc e f) p

end WhitneyCircuitPermutations
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCircuitIntrinsicPermutations
open Theorie.Matroides
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem whitney_circuit_matroid_connected
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E)) :
    MatroidCircuitConnected G.graphicMatroid := by
  intro e f
  exact Or.inr ⟨Set.univ, hC, Set.mem_univ _, Set.mem_univ _⟩

theorem whitney_circuit_perm_twoIsomorphic_intrinsic
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hcard : 3 ≤ Fintype.card E)
    (p : Equiv.Perm E) : WhitneyTwoIsomorphic G G p := by
  have hm := whitney_circuit_matroid_connected G hC
  have hc : ∀ u v : V, G.Reaches u v :=
    G.reaches_all_of_graphicMatroid_connected hi hm
  exact whitney_circuit_perm_twoIsomorphic G hC hi hcard hc p

end WhitneyCircuitIntrinsicPermutations
end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneyCircuitPartition
open Theorie.Matroides
variable {V E : Type*} [Fintype V] [Fintype E]

open Classical in
theorem whitney_circuit_exists_adjacent_partition
    (G : Network V E)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hcard : 3 ≤ Fintype.card E)
    (hn : ∃ e f : E, e ≠ f) (e : E) :
    ∃ (g : E) (a c : V), e ≠ g ∧ a ≠ c ∧
      G.edgePartBoundary ({e,g} : Set E) = ({a,c} : Set V) := by
  obtain ⟨g, hge, hg, _⟩ :=
    whitney_circuit_incident_pair G hC hi hn (G.head e) e (Or.inr rfl)
  have finish (c : V)
      (hg : (G.tail g = G.head e ∧ G.head g = c) ∨
        (G.tail g = c ∧ G.head g = G.head e)) :
      ∃ (g : E) (a c : V), e ≠ g ∧ a ≠ c ∧
        G.edgePartBoundary ({e,g} : Set E) = ({a,c} : Set V) := by
    have he : (G.tail e = G.tail e ∧ G.head e = G.head e) ∨
        (G.tail e = G.head e ∧ G.head e = G.tail e) := Or.inl ⟨rfl,rfl⟩
    obtain ⟨_, _, hac⟩ := whitney_circuit_adjacent_pair_distinct G hC hcard
      e g hge.symm (G.tail e) (G.head e) c he hg
    exact ⟨g, G.tail e, c, hge.symm, hac,
      whitney_circuit_adjacent_pair_boundary G hC hi hcard
        e g hge.symm (G.tail e) (G.head e) c he hg⟩
  rcases hg with ht | hh
  · exact finish (G.head g) (Or.inl ⟨ht,rfl⟩)
  · exact finish (G.tail g) (Or.inr ⟨rfl,hh⟩)

end WhitneyCircuitPartition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyCircuitAlignment
open Theorie.Matroides
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

omit [Fintype V] [Fintype E] in
open Classical in
theorem whitney_circuit_align_pair
    (H : Network W F) (f : E ≃ F)
    (hC : H.graphicMatroid.IsCircuit (Set.univ : Set F))
    (hi : ∀ w : W, ∃ j : F, H.tail j = w ∨ H.head j = w)
    (hcard : 3 ≤ Fintype.card F)
    (e g : E) (k : F) (heg : e ≠ g) (hek : f e ≠ k) :
    ∃ q : Equiv.Perm F,
      WhitneyTwoIsomorphic H H q ∧
      (f.trans q) e = f e ∧ (f.trans q) g = k := by
  let q := Equiv.swap (f g) k
  refine ⟨q, whitney_circuit_perm_twoIsomorphic_intrinsic H hC hi hcard q, ?_, ?_⟩
  · have hfg : f e ≠ f g := fun h => heg (f.injective h)
    exact Equiv.swap_apply_of_ne_of_ne hfg hek
  · exact Equiv.swap_apply_left (f g) k

end WhitneyCircuitAlignment
end Theorie.Reseaux
