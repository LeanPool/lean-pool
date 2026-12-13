/-
Copyright (c) 2026 buncho fais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: buncho fais
-/

module

public import LeanPool.BicyclicCores.CoreReduction
import Lean.Elab.Tactic.Omega

/-!
# Paths, saturated cycles, and graphs of degree zero or two

The saturation and cycle-existence arguments use finite ambient graphs.
-/

@[expose] public section

namespace BicyclicCores

open SimpleGraph
open scoped BigOperators

namespace CycleDecomposition

variable {V : Type} {G : SimpleGraph V}

/-- The edges of a walk, retaining the ambient vertex type. -/
abbrev walkGraph {a b : V} (p : G.Walk a b) : SimpleGraph V :=
  p.toSubgraph.spanningCoe

theorem walkGraph_le {a b : V} (p : G.Walk a b) : walkGraph p ≤ G :=
  p.toSubgraph.spanningCoe_le

theorem walkGraph_degree_zero {a b v : V} (p : G.Walk a b)
    (hv : v ∉ p.support) : ((walkGraph p).neighborSet v).ncard = 0 := by
  have he : p.toSubgraph.neighborSet v = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hv (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hw))
  rw [Subgraph.neighborSet_spanningCoe, he, Set.ncard_empty]

theorem cycle_degree {a v : V} {p : G.Walk a a} (hp : p.IsCycle)
    (hv : v ∈ p.support) : ((walkGraph p).neighborSet v).ncard = 2 :=
  hp.ncard_neighborSet_toSubgraph_eq_two hv

theorem path_degree_internal {a b v : V} {p : G.Walk a b} (hp : p.IsPath)
    (hv : v ∈ p.support) (ha : v ≠ a) (hb : v ≠ b) :
    ((walkGraph p).neighborSet v).ncard = 2 := by
  obtain ⟨i, hi, hle⟩ := p.mem_support_iff_exists_getVert.mp hv
  have h0 : i ≠ 0 := by intro h; subst h; exact ha (by simpa using hi.symm)
  have hlt : i < p.length := by
    by_contra hn
    have he : i = p.length := by omega
    subst he
    exact hb (by simpa using hi.symm)
  rw [← hi]
  exact hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 hlt

theorem path_degree_start {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hab : a ≠ b) : ((walkGraph p).neighborSet a).ncard = 1 := by
  rw [Subgraph.neighborSet_spanningCoe,
    hp.neighborSet_toSubgraph_startpoint (Walk.not_nil_of_ne hab)]
  simp

theorem path_degree_end {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hab : a ≠ b) : ((walkGraph p).neighborSet b).ncard = 1 := by
  rw [Subgraph.neighborSet_spanningCoe,
    hp.neighborSet_toSubgraph_endpoint (Walk.not_nil_of_ne hab)]
  simp

theorem degree_sdiff [Finite V] {H : SimpleGraph V} (hle : H ≤ G) (v : V) :
    ((G \ H).neighborSet v).ncard =
      (G.neighborSet v).ncard - (H.neighborSet v).ncard := by
  rw [neighborSet_sdiff]
  exact Set.ncard_sdiff (neighborSet_mono hle v)

/-- A subgraph using every neighbor at a vertex is locally the whole graph. -/
theorem saturated_neighbors [Finite V] {H : SimpleGraph V} (hle : H ≤ G) {v : V}
    (hcard : (G.neighborSet v).ncard ≤ (H.neighborSet v).ncard) :
    H.neighborSet v = G.neighborSet v :=
  Set.eq_of_subset_of_ncard_le (neighborSet_mono hle v) hcard

/-- Adjacency-closed sets contain every vertex reachable from one of their vertices. -/
theorem mem_of_reachable {S : Set V}
    (hclosed : ∀ ⦃v w⦄, v ∈ S → G.Adj v w → w ∈ S)
    {a b : V} (ha : a ∈ S) (hab : G.Reachable a b) : b ∈ S := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact ha
  | cons h p ih => exact ih (hclosed ha h)

theorem cycle_closed [Finite V] {a : V} {p : G.Walk a a} (hp : p.IsCycle)
    (hdeg : ∀ v ∈ p.support, (G.neighborSet v).ncard ≤ 2)
    {v w : V} (hv : v ∈ p.support) (hadj : G.Adj v w) : w ∈ p.support := by
  have he := saturated_neighbors (walkGraph_le p)
    ((hdeg v hv).trans_eq (cycle_degree hp hv).symm)
  have hm : w ∈ (walkGraph p).neighborSet v := he.symm ▸ hadj
  have hm' : p.toSubgraph.Adj v w := hm
  exact p.mem_verts_toSubgraph.mp hm'.snd_mem

/-- A cycle whose vertices have degree two contains their whole connected component. -/
theorem cycle_contains_reachable [Finite V] {a b : V} {p : G.Walk a a} (hp : p.IsCycle)
    (hdeg : ∀ v ∈ p.support, (G.neighborSet v).ncard ≤ 2)
    (hab : G.Reachable a b) : b ∈ p.support :=
  mem_of_reachable (G := G) (S := {v | v ∈ p.support})
    (fun _ _ hv h => cycle_closed hp hdeg hv h) p.start_mem_support hab

/-- A vertex of degree two in a finite graph with degrees zero or two lies on a cycle. -/
theorem exists_cycle_at_of_zero_or_two [Finite V]
    (hdeg : ∀ v, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 2)
    (a : V) (ha : (G.neighborSet a).ncard = 2) :
    ∃ p : G.Walk a a, p.IsCycle := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let C := G.connectedComponentMk a
  have hCa : a ∈ C.supp := rfl
  have htransfer (v : C) : C.toSimpleGraph.degree v = G.degree v :=
    G.degree_induce_of_neighborSet_subset
      (fun _ hw => C.mem_supp_of_adj_mem_supp v.property hw)
  have hapos : 0 < G.degree a := by rw [← G.ncard_neighborSet, ha]; omega
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp hapos
  have hCb := C.mem_supp_of_adj_mem_supp hCa hab
  let _ : Nontrivial C := ⟨⟨⟨a, hCa⟩, ⟨b, hCb⟩, fun h => hab.ne (congrArg Subtype.val h)⟩⟩
  have htwo (v : C) : C.toSimpleGraph.degree v = 2 := by
    have hpos := C.connected_toSimpleGraph.preconnected.degree_pos_of_nontrivial v
    rw [htransfer] at hpos ⊢
    rw [← G.ncard_neighborSet] at hpos ⊢
    rcases hdeg v with h | h
    · omega
    · exact h
  have hcount : Nat.card C ≤ C.toSimpleGraph.edgeSet.ncard := by
    have hsum := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
    simp only [htwo, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      edgeFinset_card] at hsum
    simp only [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card',
      Set.toFinset_card] at *
    omega
  obtain ⟨u, c, hc⟩ := C.toSimpleGraph.exists_isCycle_of_card_le hcount
  let q := c.map C.toSimpleGraph_hom
  have hq : q.IsCycle := hc.map Subtype.val_injective
  have haq : a ∈ q.support := cycle_contains_reachable hq
    (fun v _ => by rcases hdeg v with h | h <;> omega)
    (C.reachable_of_mem_supp u.property hCa)
  exact ⟨q.rotate a haq, hq.rotate haq⟩

@[simp] theorem walkGraph_mapLe {H : SimpleGraph V} (hle : H ≤ G)
    {a b : V} (p : H.Walk a b) : walkGraph (p.mapLe hle) = walkGraph p := by
  ext v w
  exact Walk.adj_toSubgraph_mapLe hle

theorem exists_cycle_in [Finite V] {H : SimpleGraph V} (hle : H ≤ G)
    (hdeg : ∀ v, (H.neighborSet v).ncard = 0 ∨ (H.neighborSet v).ncard = 2)
    (a : V) (ha : (H.neighborSet a).ncard = 2) :
    ∃ p : G.Walk a a, p.IsCycle ∧ walkGraph p ≤ H := by
  obtain ⟨p, hp⟩ := exists_cycle_at_of_zero_or_two hdeg a ha
  refine ⟨p.mapLe hle, hp.mapLe hle, ?_⟩
  rw [walkGraph_mapLe]
  exact walkGraph_le p

theorem degree_sup [Finite V] {H K : SimpleGraph V} (hd : Disjoint H K) (v : V) :
    ((H ⊔ K).neighborSet v).ncard =
      (H.neighborSet v).ncard + (K.neighborSet v).ncard := by
  rw [neighborSet_sup, Set.ncard_union_eq]
  exact (disjoint_neighborSet.mpr hd) v

/-- A nonempty locally saturated subgraph of a connected finite graph is the whole graph. -/
theorem eq_of_saturated [Finite V] (hconn : G.Connected) {H : SimpleGraph V}
    (hle : H ≤ G) (a : V) (ha : 0 < (H.neighborSet a).ncard)
    (hsat : ∀ v, 0 < (H.neighborSet v).ncard →
      (G.neighborSet v).ncard ≤ (H.neighborSet v).ncard) : G = H := by
  have hall (v : V) : 0 < (H.neighborSet v).ncard := by
    apply mem_of_reachable (G := G) (S := {v | 0 < (H.neighborSet v).ncard})
      (fun v w hv hadj => ?_) ha (hconn a v)
    have he := saturated_neighbors hle (hsat v hv)
    have hH : H.Adj v w := by
      change w ∈ H.neighborSet v
      rw [he]
      exact hadj
    change 0 < (H.neighborSet w).ncard
    rw [Set.ncard_pos]
    exact ⟨v, hH.symm⟩
  apply le_antisymm ?_ hle
  intro v w hvw
  change w ∈ H.neighborSet v
  rw [saturated_neighbors hle (hsat v (hall v))]
  exact hvw

theorem walkGraph_degree_pos_iff {a b v : V} {p : G.Walk a b}
    (hn : ¬ p.Nil) : 0 < ((walkGraph p).neighborSet v).ncard ↔ v ∈ p.support := by
  rw [Subgraph.neighborSet_spanningCoe, Set.ncard_pos p.finite_neighborSet_toSubgraph]
  constructor
  · rintro ⟨w, hw⟩
    exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hw)
  · intro hv
    obtain ⟨e, he, hve⟩ := (p.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact ⟨w, p.adj_toSubgraph_iff_mem_edges.mpr he⟩

theorem vertices_of_cover_two {a b c d v : V}
    (p : G.Walk a b) (q : G.Walk c d) (hcover : G = walkGraph p ⊔ walkGraph q)
    (hpos : 0 < (G.neighborSet v).ncard) : v ∈ p.support ∨ v ∈ q.support := by
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne.symm
  have hadj : (walkGraph p ⊔ walkGraph q).Adj v w := by rw [← hcover]; exact hw
  rcases hadj with h | h
  · exact Or.inl (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h))
  · exact Or.inr (q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert h))

theorem vertices_of_cover_three {a b c d e f v : V}
    (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f)
    (hcover : G = walkGraph p ⊔ walkGraph q ⊔ walkGraph r)
    (hpos : 0 < (G.neighborSet v).ncard) : v ∈ p.support ∨ v ∈ q.support ∨ v ∈ r.support := by
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne.symm
  have hadj : (walkGraph p ⊔ walkGraph q ⊔ walkGraph r).Adj v w := by
    rw [← hcover]; exact hw
  rcases hadj with (h | h) | h
  · exact Or.inl (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h))
  · exact Or.inr (Or.inl (q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert h)))
  · exact Or.inr (Or.inr (r.mem_verts_toSubgraph.mp (r.toSubgraph.edge_vert h)))

@[simp] theorem walkGraph_append {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    walkGraph (p.append q) = walkGraph p ⊔ walkGraph q := by
  simp only [walkGraph, Walk.toSubgraph_append, Subgraph.sup_spanningCoe]

@[simp] theorem walkGraph_reverse {a b : V} (p : G.Walk a b) :
    walkGraph p.reverse = walkGraph p := by
  simp only [walkGraph, Walk.toSubgraph_reverse]

theorem walkGraph_disjoint_iff {a b c d : V} (p : G.Walk a b) (q : G.Walk c d) :
    Disjoint (walkGraph p) (walkGraph q) ↔ p.edges.Disjoint q.edges := by
  rw [← disjoint_edgeSet, Subgraph.edgeSet_spanningCoe, Subgraph.edgeSet_spanningCoe,
    Walk.edgeSet_toSubgraph, Walk.edgeSet_toSubgraph]
  exact Set.disjoint_left.trans List.disjoint_left.symm

end CycleDecomposition

end BicyclicCores
