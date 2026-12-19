/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The auxiliary graph for the inactive forest in Definition 3.1.
All active positions are linked to an auxiliary root and all original
active–active edges are omitted. -/

@[expose] public section

namespace EN.Certificate

variable {V : Type*}

/-- Two new marked positions of the auxiliary graph are adjacent exactly
when the original edge touches an inactive position. The auxiliary root
is joined to each active position. -/
def statusForest (G : SimpleGraph V) (active : V → Bool) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some v => active v = true
    | some v, none => active v = true
    | some v, some w => G.Adj v w ∧ ¬ (active v = true ∧ active w = true)
  symm := by
    refine ⟨?_⟩
    rintro (_ | v) (_ | w) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, fun hh => h.2 hh.symm⟩
  loopless := by
    refine ⟨?_⟩
    rintro (_ | v) h
    · exact h
    · exact G.irrefl h.1

instance (G : SimpleGraph V) [DecidableRel G.Adj] (active : V → Bool) :
    DecidableRel (statusForest G active).Adj
  | none, none => inferInstanceAs (Decidable False)
  | none, some v => inferInstanceAs (Decidable (active v = true))
  | some v, none => inferInstanceAs (Decidable (active v = true))
  | some v, some w => inferInstanceAs
      (Decidable (G.Adj v w ∧ ¬ (active v = true ∧ active w = true)))

private theorem map_reachable {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : V → W) (h : ∀ ⦃v w⦄, G.Adj v w → G'.Reachable (f v) (f w))
    {v w : V} (hr : G.Reachable v w) : G'.Reachable (f v) (f w) := by
  obtain ⟨walk⟩ := hr
  induction walk with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons edge _ ih => exact (h edge).trans ih

/-- Every connected ambient graph with an active position gives a connected
auxiliary graph. Paths between active positions can go through its root. -/
theorem statusForest_connected (G : SimpleGraph V) (active : V → Bool)
    (conn : G.Connected) (u : V) (hu : active u = true) :
    (statusForest G active).Connected := by
  have h (v w : V) (hvw : G.Adj v w) :
      (statusForest G active).Reachable (some v) (some w) := by
    by_cases ha : active v = true ∧ active w = true
    · exact (show (statusForest G active).Adj (some v) none from ha.1).reachable.trans
        (show (statusForest G active).Adj none (some w) from ha.2).reachable
    · exact (show (statusForest G active).Adj (some v) (some w) from ⟨hvw, ha⟩).reachable
  have toRoot : ∀ v, (statusForest G active).Reachable v none := by
    rintro (_ | v)
    · exact SimpleGraph.Reachable.rfl
    · exact (map_reachable some h (conn v u)).trans
        (show (statusForest G active).Adj (some u) none from hu).reachable
  exact ⟨fun v w => (toRoot v).trans (toRoot w).symm⟩

/-- If the active subgraph is connected, a walk through the auxiliary root
can be replaced by an active walk in the original graph. -/
theorem connected_of_statusForest (G : SimpleGraph V) (active : V → Bool)
    (conn : (G.induce {v | active v = true}).Connected)
    (forest : (statusForest G active).Connected) : G.Connected := by
  obtain ⟨⟨u, hu⟩⟩ := conn.nonempty
  let : Nonempty V := ⟨u⟩
  let f : Option V → V := fun v => v.getD u
  let embedding := SimpleGraph.Embedding.induce (G := G) {v | active v = true}
  have hf : ∀ ⦃v w⦄, (statusForest G active).Adj v w → G.Reachable (f v) (f w) := by
    rintro (_ | v) (_ | w) h
    · exact h.elim
    · exact (conn ⟨u, hu⟩ ⟨w, h⟩).map embedding.toHom
    · exact (conn ⟨v, h⟩ ⟨u, hu⟩).map embedding.toHom
    · exact h.1.reachable
  exact ⟨fun v w => map_reachable f hf (forest (some v) (some w))⟩

/-- Edges of the original structure that touch at least one inactive position. -/
def peripheral (G : SimpleGraph V) (active : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ (active x = true ∧ active y = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hh => h.2 hh.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Embed host vertices into the graph enlarged by a new distinguished vertex. -/
def optionSome : V ↪ Option V :=
  ⟨some, fun _ _ => Option.some.inj⟩

/-- The unordered edge from the distinguished vertex to a host vertex. -/
def rootEdge : V ↪ Sym2 (Option V) where
  toFun v := s(none, some v)
  inj' := by
    intro x y h
    simpa [Sym2.eq_iff] using h

@[simp] private theorem optionSome_apply (v : V) : optionSome v = some v := rfl

@[simp] private theorem rootEdge_apply (v : V) : rootEdge v = s(none, some v) := rfl

/-- The set of edges from the distinguished vertex to the active host vertices. -/
def rootEdges (active : V → Bool) : Set (Sym2 (Option V)) :=
  rootEdge '' {v | active v = true}

private theorem edgeSet_statusForest (G : SimpleGraph V) (active : V → Bool) :
    (statusForest G active).edgeSet =
      optionSome.sym2Map '' (peripheral G active).edgeSet ∪ rootEdges active := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    cases x with
    | none => cases y <;> simp [statusForest, rootEdges, Sym2.exists, peripheral,
        Function.Embedding.sym2Map_apply]
    | some x =>
      cases y with
      | none => simp [statusForest, rootEdges, Sym2.exists, peripheral,
          Function.Embedding.sym2Map_apply]
      | some y =>
        suffices
            (G.Adj x y ∧ ¬(active x = true ∧ active y = true)) ↔
              ∃ u v, (G.Adj u v ∧ ¬(active u = true ∧ active v = true)) ∧
                (u = x ∧ v = y ∨ u = y ∧ v = x) by
          simpa [statusForest, rootEdges, Sym2.exists, peripheral,
            Function.Embedding.sym2Map_apply] using this
        constructor
        · intro h
          exact ⟨x, y, h, Or.inl ⟨rfl, rfl⟩⟩
        · rintro ⟨u, v, h, hxy | hyx⟩
          · rcases hxy with ⟨rfl, rfl⟩
            exact h
          · rcases hyx with ⟨rfl, rfl⟩
            exact ⟨h.1.symm, fun he => h.2 he.symm⟩

private theorem statusForest_edges_disjoint (G : SimpleGraph V) (active : V → Bool) :
    Disjoint (optionSome.sym2Map '' (peripheral G active).edgeSet) (rootEdges active) := by
  rw [Set.disjoint_left]
  rintro e ⟨⟨x, y⟩, _, rfl⟩ ⟨v, _, hv⟩
  change s(none, some v) = s(some x, some y) at hv
  simp at hv

/-- The auxiliary graph contains one edge per active position, plus the
original edges with an inactive endpoint. -/
theorem statusForest_edge_count [Finite V] (G : SimpleGraph V) (active : V → Bool) :
    Nat.card (statusForest G active).edgeSet =
      Nat.card (peripheral G active).edgeSet + Nat.card {v // active v = true} := by
  classical
  let _ := Fintype.ofFinite V
  rw [edgeSet_statusForest]
  change Set.ncard (optionSome.sym2Map '' (peripheral G active).edgeSet ∪ rootEdges active) = _
  rw [Set.ncard_union_eq (statusForest_edges_disjoint G active)]
  rw [Set.ncard_image_of_injective _ optionSome.sym2Map.injective, rootEdges,
    Set.ncard_image_of_injective _ rootEdge.injective]
  rfl

/-- Connectedness and the number of edges touching inactive vertices
characterize the attached forest condition. -/
theorem statusForest_isTree_iff [Fintype V] (G : SimpleGraph V) (active : V → Bool)
    (hA : (G.induce {v | active v = true}).Connected) :
    (statusForest G active).IsTree ↔
      G.Connected ∧
      Nat.card (peripheral G active).edgeSet + Nat.card {v // active v = true} = Fintype.card V
        := by
  rw [SimpleGraph.isTree_iff_connected_and_card, statusForest_edge_count]
  have eqCard : Nat.card (Option V) = Fintype.card V + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option]
  rw [eqCard, Nat.add_right_cancel_iff]
  refine and_congr_left fun _ => ⟨connected_of_statusForest G active hA, ?_⟩
  intro hG
  obtain ⟨⟨v, hv⟩⟩ := hA.nonempty
  exact statusForest_connected G active hG v hv

/-- In an acyclic finite graph on a nonempty vertex set, the number of
edges is at most one less than the number of vertices. -/
theorem acyclic_card_bound [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) :
    Nat.card G.edgeSet + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨T, hle, _, hT⟩ :=
    SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic (G := ⊤) le_top hG
  have hcard := hT.card_edgeFinset
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  exact (Nat.add_le_add_right (Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)) 1).trans
    hcard.le

/-- Equality in the forest edge count forces connectedness. -/
theorem acyclic_isTree_of_card_eq [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (hcard : Nat.card G.edgeSet + 1 = Fintype.card V) :
    G.IsTree := by
  classical
  obtain ⟨T, hle, _, hT⟩ :=
    SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic (G := ⊤) le_top hG
  have he : G.edgeFinset.card = T.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hcard
    exact Nat.add_right_cancel (hcard.trans hT.card_edgeFinset.symm)
  have ht : T ≤ G := SimpleGraph.edgeFinset_subset_edgeFinset.mp
    (Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle) he.ge).ge
  exact (le_antisymm hle ht) ▸ hT

end EN.Certificate
