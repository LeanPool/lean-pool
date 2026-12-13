/-
Copyright (c) 2026 buncho fais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: buncho fais
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Lean.Elab.Tactic.Omega

/-!
# Extracting a connected core with exactly one excess edge

The argument uses connected-component counting, a spanning tree with two
additional edges, and repeated deletion of leaves. It does not enumerate
drawings or crossing-order candidates.
-/

@[expose] public section

namespace BicyclicCores

open SimpleGraph
open scoped BigOperators

/-- A finite connected subgraph with one excess edge and no vertices of
degree zero or one, accompanied by its injection into the original graph. -/
structure BicyclicCore {V : Type} (G : SimpleGraph V) where
  /-- The finite vertex type retained after pruning leaves. -/
  Vertex : Type
  finite_vertex : Finite Vertex
  /-- The connected graph with one more edge than vertex. -/
  graph : SimpleGraph Vertex
  /-- An injective graph homomorphism into the ambient graph. -/
  inclusion : Copy graph G
  connected : graph.Connected
  edge_count : Nat.card graph.edgeSet = Nat.card Vertex + 1
  min_degree : ∀ v : Vertex, 2 ≤ (graph.neighborSet v).ncard

attribute [instance] BicyclicCore.finite_vertex

/-- Compose the certified inclusion with another graph inclusion. -/
def BicyclicCore.mapInclusion {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (C : BicyclicCore H) (f : Copy H G) : BicyclicCore G where
  Vertex := C.Vertex
  finite_vertex := C.finite_vertex
  graph := C.graph
  inclusion := f.comp C.inclusion
  connected := C.connected
  edge_count := C.edge_count
  min_degree := C.min_degree

/-- For a finite graph of minimum degree two, the total excess of degrees over two
is twice the excess of edges over vertices. -/
theorem degree_excess_sum_eq_iff {V : Type} [Fintype V] (G : SimpleGraph V)
    (hminimum : ∀ v, 2 ≤ (G.neighborSet v).ncard) (excess : ℕ) :
    (∑ v : V, ((G.neighborSet v).ncard - 2)) = 2 * excess ↔
      Nat.card G.edgeSet = Nat.card V + excess := by
  classical
  have hsum : (∑ v : V, ((G.neighborSet v).ncard - 2)) +
      2 * Nat.card V = 2 * Nat.card G.edgeSet := by
    calc
      _ = ∑ v : V, (((G.neighborSet v).ncard - 2) + 2) := by
        simp [Finset.sum_add_distrib, Nat.card_eq_fintype_card, mul_comm]
      _ = ∑ v : V, G.degree v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← G.ncard_neighborSet]
        exact Nat.sub_add_cancel (hminimum v)
      _ = 2 * Nat.card G.edgeSet := by
        rw [G.sum_degrees_eq_twice_card_edges, edgeFinset_card, Nat.card_eq_fintype_card]
  omega

/-- The total amount by which degrees exceed two is exactly two. -/
theorem BicyclicCore.degree_excess_sum {V : Type} {G : SimpleGraph V}
    (C : BicyclicCore G) [Fintype C.Vertex] :
    ∑ v : C.Vertex, ((C.graph.neighborSet v).ncard - 2) = 2 :=
  (degree_excess_sum_eq_iff C.graph C.min_degree 1).mpr C.edge_count

/-- Every vertex of the extracted core has degree at most four. -/
theorem BicyclicCore.degree_le_four {V : Type} {G : SimpleGraph V}
    (C : BicyclicCore G) (v : C.Vertex) :
    (C.graph.neighborSet v).ncard ≤ 4 := by
  classical
  let _ : Fintype C.Vertex := Fintype.ofFinite _
  have hterm : (C.graph.neighborSet v).ncard - 2 ≤
      ∑ w : C.Vertex, ((C.graph.neighborSet w).ncard - 2) :=
    Finset.single_le_sum (f := fun w : C.Vertex => (C.graph.neighborSet w).ncard - 2)
      (fun w _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [C.degree_excess_sum] at hterm
  omega

namespace CoreReduction

variable {V : Type} [Finite V] (G : SimpleGraph V)

/-- At least one component inherits the strict excess of edges. -/
theorem exists_component_with_excess
    (h : Nat.card V < Nat.card G.edgeSet) :
    ∃ c : G.ConnectedComponent,
      Nat.card c < Nat.card c.toSimpleGraph.edgeSet := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  by_contra hn
  have hle (c : G.ConnectedComponent) :
      Nat.card c.toSimpleGraph.edgeSet ≤ Nat.card c :=
    Nat.le_of_not_gt (fun hc => hn ⟨c, hc⟩)
  have hsum : (∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard) ≤
      ∑ c : G.ConnectedComponent, c.supp.ncard := by
    apply Finset.sum_le_sum
    intro c _
    rw [ConnectedComponent.ncard_supp]
    exact hle c
  rw [G.sum_connectedComponent_ncard_edgeSet,
    G.sum_connectedComponent_ncard_supp] at hsum
  exact (Nat.not_le_of_gt h) hsum

/-- Retain a spanning tree and enough edges to have exactly one excess edge. -/
theorem exists_connected_one_excess (hconn : G.Connected)
    (h : Nat.card V < Nat.card G.edgeSet) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Connected ∧
      Nat.card H.edgeSet = Nat.card V + 1 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have htcard := hT.card_edgeFinset
  have hGcard : Fintype.card V + 1 ≤ G.edgeFinset.card := by
    rw [G.edgeFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨s, hTs, hsG, hscard⟩ := Finset.exists_subsuperset_card_eq
    (edgeFinset_mono hTG) (show T.edgeFinset.card ≤ Fintype.card V + 1 by omega) hGcard
  let H := SimpleGraph.fromEdgeSet (s : Set (Sym2 V))
  have hTH : T ≤ H := by
    rw [le_fromEdgeSet_iff]
    intro e he
    exact hTs (T.mem_edgeFinset.mpr he)
  have hHG : H ≤ G := by
    rw [fromEdgeSet_le]
    intro e he
    exact G.mem_edgeFinset.mp (hsG he.1)
  have hEdges : H.edgeSet = (s : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet]
    ext e
    constructor
    · exact fun he => he.1
    · intro he
      exact ⟨he, G.not_isDiag_of_mem_edgeFinset (hsG he)⟩
  refine ⟨H, hHG, hT.connected.mono hTH, ?_⟩
  change H.edgeSet.ncard = Nat.card V + 1
  rw [hEdges, Set.ncard_coe_finset, Nat.card_eq_fintype_card, hscard]

private theorem prune_leaves_aux (n : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      G.Connected → Nat.card G.edgeSet = Nat.card V + 1 →
      Nonempty (BicyclicCore G) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn hconn hcount
    classical
    by_cases hmin : ∀ v : V, 2 ≤ (G.neighborSet v).ncard
    · exact ⟨{
        Vertex := V
        finite_vertex := inferInstance
        graph := G
        inclusion := Copy.id G
        connected := hconn
        edge_count := hcount
        min_degree := hmin
      }⟩
    · obtain ⟨v, hv⟩ := not_forall.mp hmin
      have hne : G ≠ ⊥ := by
        intro hbot
        simp [hbot] at hcount
      obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hne
      let _ : Nontrivial V := ⟨⟨a, b, hab.ne⟩⟩
      have hpos := hconn.preconnected.degree_pos_of_nontrivial v
      have hdegree : G.degree v = 1 := by
        rw [G.ncard_neighborSet] at hv
        omega
      let J := G.induce ({v}ᶜ : Set V)
      have hJconn : J.Connected :=
        hconn.induce_compl_singleton_of_degree_eq_one hdegree
      have hVcard : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
        rw [Fintype.card_compl_set]
        simp
      have hVpos : 0 < Fintype.card V := Fintype.card_pos
      have hJedges : Nat.card J.edgeSet = Nat.card G.edgeSet - 1 := by
        calc
          Nat.card J.edgeSet = J.edgeFinset.card := by
            rw [edgeFinset_card, Nat.card_eq_fintype_card]
          _ = G.edgeFinset.card - G.degree v := by
            change (G.induce {v}ᶜ).edgeFinset.card = _
            rw [card_edgeFinset_induce_compl_singleton,
              card_edgeFinset_deleteIncidenceSet]
          _ = Nat.card G.edgeSet - 1 := by
            rw [hdegree, edgeFinset_card, Nat.card_eq_fintype_card]
      have hJcount : Nat.card J.edgeSet = Nat.card ↥({v}ᶜ : Set V) + 1 := by
        rw [hJedges, hcount]
        simp only [Nat.card_eq_fintype_card]
        omega
      obtain ⟨C⟩ := ih (Fintype.card ↥({v}ᶜ : Set V)) (by omega)
        ↥({v}ᶜ : Set V) J rfl hJconn hJcount
      exact ⟨C.mapInclusion (Copy.induce G {v}ᶜ)⟩

/-- Delete leaves until a connected graph with one excess edge has minimum
degree at least two. Both edge and vertex counts decrease by one per step. -/
theorem prune_leaves (hconn : G.Connected)
    (hcount : Nat.card G.edgeSet = Nat.card V + 1) :
    Nonempty (BicyclicCore G) := by
  let _ := Fintype.ofFinite V
  exact prune_leaves_aux (Fintype.card V) V G rfl hconn hcount

/-- Every finite graph with more edges than vertices contains a connected
subgraph with exactly one excess edge and minimum degree at least two. -/
theorem exists_bicyclic_core (h : Nat.card V < Nat.card G.edgeSet) :
    Nonempty (BicyclicCore G) := by
  classical
  obtain ⟨c, hc⟩ := exists_component_with_excess G h
  obtain ⟨H, hHG, hconn, hcount⟩ :=
    exists_connected_one_excess c.toSimpleGraph c.connected_toSimpleGraph hc
  obtain ⟨C⟩ := prune_leaves H hconn hcount
  exact ⟨(C.mapInclusion (Copy.ofLE H c.toSimpleGraph hHG)).mapInclusion
    (Copy.induce G c.supp)⟩

end CoreReduction

end BicyclicCores
