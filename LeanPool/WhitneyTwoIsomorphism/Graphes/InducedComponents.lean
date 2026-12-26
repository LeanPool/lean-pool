/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.VertexSeparators

/-! # Components of induced graphs in the ambient graph

Transport connectivity back to the ambient vertex type and isolate a
component avoiding two adjacent distinguished vertices after deletion.
No embedding or electrical hypotheses are needed.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {V : Type*} (G : SimpleGraph V)

/-- The ambient support of an induced component induces a connected graph. -/
theorem componentVertices_connected (S : Set V)
    (C : (G.induce S).ConnectedComponent) :
    (G.induce (componentVertices G S C)).Connected := by
  let f : C.toSimpleGraph →g G.induce (componentVertices G S C) :=
    { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
      map_rel' := by
        intro x y h
        exact h }
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨x, hx, he⟩ := v.property
    refine ⟨⟨x, hx⟩, ?_⟩
    exact Subtype.ext he
  exact SimpleGraph.Connected.map f hf C.connected_toSimpleGraph

/-- Distinct induced components have no ambient edge between them. -/
theorem not_adj_componentVertices {S : Set V}
    {C D : (G.induce S).ConnectedComponent} (hCD : C ≠ D)
    {u v : V} (hu : u ∈ componentVertices G S C)
    (hv : v ∈ componentVertices G S D) : ¬ G.Adj u v := by
  intro huv
  have hn : v ∉ componentVertices G S C := by
    intro h
    exact (Set.disjoint_left.mp (componentVertices_disjoint G hCD)) h hv
  have hB : v ∈ vertexBoundary G (componentVertices G S C) :=
    (mem_vertexBoundary G).mpr ⟨hn, u, hu, huv⟩
  have hnotS : v ∉ S := vertexBoundary_componentVertices_subset G S C hB
  exact hnotS (componentVertices_subset G S D hv)

/-- A nonempty disconnected induced graph has two distinct components. -/
theorem exists_distinct_induced_components (S : Set V) (hS : S.Nonempty)
    (hn : ¬ (G.induce S).Connected) :
    ∃ C D : (G.induce S).ConnectedComponent, C ≠ D := by
  classical
  obtain ⟨x, hx⟩ := hS
  let u : S := ⟨x, hx⟩
  by_contra h
  apply hn
  refine (G.induce S).connected_iff_exists_forall_reachable.mpr ⟨u, ?_⟩
  intro v
  apply SimpleGraph.ConnectedComponent.exact
  by_contra hne
  exact h ⟨(G.induce S).connectedComponentMk u,
    (G.induce S).connectedComponentMk v, hne⟩

/-- If two distinguished vertices are adjacent, at most one retained
component meets their pair. This works even when either is deleted. -/
theorem exists_induced_component_avoiding_adjacent (S : Set V)
    (hS : S.Nonempty) (hn : ¬ (G.induce S).Connected)
    {a b : V} (hab : G.Adj a b) :
    ∃ C D : (G.induce S).ConnectedComponent,
      C ≠ D ∧ a ∉ componentVertices G S C ∧
        b ∉ componentVertices G S C := by
  classical
  obtain ⟨C, D, hCD⟩ := exists_distinct_induced_components G S hS hn
  have hd := Set.disjoint_left.mp (componentVertices_disjoint G hCD)
  by_cases ha : a ∈ componentVertices G S C
  · refine ⟨D, C, Ne.symm hCD, ?_, ?_⟩
    · exact fun h => hd ha h
    · intro hb
      exact not_adj_componentVertices G hCD ha hb hab
  · by_cases hb : b ∈ componentVertices G S C
    · refine ⟨D, C, Ne.symm hCD, ?_, ?_⟩
      · intro h
        exact not_adj_componentVertices G hCD hb h hab.symm
      · exact fun h => hd hb h
    · exact ⟨C, D, hCD, ha, hb⟩

end Theorie.Reseaux
