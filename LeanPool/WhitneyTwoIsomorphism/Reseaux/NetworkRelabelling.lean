/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.RootedForests
public import LeanPool.WhitneyTwoIsomorphism.Graphes.Incidence

/-! # Relabeling indexed networks -/

/- Adapted from Théorie, VertexCriticalRelabelling.lean, SignedPolarDuality.lean and
   DoubleRootedForestTransport.lean. The independent relabeling definitions and
   reachability lemmas are grouped with the graph development.
   https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9 -/

@[expose] public section

namespace Theorie.Reseaux

variable {V U E F : Type*}

/-- Pull vertex labels back without changing any edge index. -/
def Network.reindexVertices (G : Network V E) (e : U ≃ V) : Network U E where
  tail i := e.symm (G.tail i)
  head i := e.symm (G.head i)

theorem Network.reindexVertices_incidence (G : Network V E) (e : U ≃ V)
    (R : Type*) [Ring R] (u : U) (i : E) :
    (G.reindexVertices e).incidence R u i = G.incidence R (e u) i := by
  classical
  have ht : e.symm (G.tail i) = u ↔ G.tail i = e u := by
    constructor
    · intro h
      simpa using congrArg e h
    · intro h
      simpa using congrArg e.symm h
  have hh : e.symm (G.head i) = u ↔ G.head i = e u := by
    constructor
    · intro h
      simpa using congrArg e h
    · intro h
      simpa using congrArg e.symm h
  simp [Network.incidence, Network.reindexVertices, ht, hh]

/-- Pull the edge labels back along a bijection. -/
def Network.reindexEdges (G : Network V F) (e : E ≃ F) : Network V E where
  tail i := G.tail (e i)
  head i := G.head (e i)

theorem Network.reindexEdges_incidence (G : Network V F) (e : E ≃ F)
    (R : Type*) [Ring R] (v : V) (i : E) :
    (G.reindexEdges e).incidence R v i = G.incidence R v (e i) := by
  rfl

/-- Edge relabelling preserves reachability. -/
theorem Network.reindexEdges_reaches_iff {F : Type*}
    (G : Network V F) (e : E ≃ F) (a b : V) :
    (G.reindexEdges e).Reaches a b ↔ G.Reaches a b := by
  constructor
  · intro h
    apply (G.reindexEdges e).reaches_transfer_of_edgePaths G _ h
    intro i
    exact Relation.ReflTransGen.single (Or.inl ⟨e i, rfl, rfl⟩)
  · intro h
    apply G.reaches_transfer_of_edgePaths (G.reindexEdges e) _ h
    intro i
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨e.symm i, by simp [Network.reindexEdges], by simp [Network.reindexEdges]⟩

/-- Vertex relabelling transports adjacency. -/
theorem Network.reindexVertices_adj_iff {U : Type*}
    (G : Network V E) (e : U ≃ V) (a b : U) :
    (G.reindexVertices e).Adj a b ↔ G.Adj (e a) (e b) := by
  have hs (x y : U) : (G.reindexVertices e).Step x y ↔ G.Step (e x) (e y) := by
    constructor
    · rintro ⟨i, hi, hj⟩
      exact ⟨i, by simpa [Network.reindexVertices] using congrArg e hi,
        by simpa [Network.reindexVertices] using congrArg e hj⟩
    · rintro ⟨i, hi, hj⟩
      exact ⟨i, by simp [Network.reindexVertices, hi],
        by simp [Network.reindexVertices, hj]⟩
  unfold Network.Adj
  rw [hs a b, hs b a]

/-- Vertex relabelling transports reachability in both directions. -/
theorem Network.reindexVertices_reaches_iff {U : Type*}
    (G : Network V E) (e : U ≃ V) (a b : U) :
    (G.reindexVertices e).Reaches a b ↔ G.Reaches (e a) (e b) := by
  constructor
  · intro h
    exact Relation.ReflTransGen.lift e (fun x y hxy =>
      (G.reindexVertices_adj_iff e x y).mp hxy) a b h
  · intro h
    have hh : (G.reindexVertices e).Reaches (e.symm (e a)) (e.symm (e b)) :=
      Relation.ReflTransGen.lift e.symm (fun x y hxy =>
        (G.reindexVertices_adj_iff e (e.symm x) (e.symm y)).mpr
          (by simpa using hxy)) (e a) (e b) h
    simpa using hh

/-- Edge relabelling preserves rooted forests. -/
theorem Network.isRootedForest_reindexEdges_iff {F : Type*} [Finite V]
    [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    (G : Network V F) (e : E ≃ F) (P : Finset V) :
    (G.reindexEdges e).IsRootedForest P ↔ G.IsRootedForest P := by
  classical
  let := Fintype.ofFinite V
  rw [(G.reindexEdges e).isRootedForest_iff_reachesBoundary_card P,
    G.isRootedForest_iff_reachesBoundary_card P, Fintype.card_congr e]
  have hr : (G.reindexEdges e).ReachesBoundary P ↔ G.ReachesBoundary P := by
    constructor
    · intro h v
      obtain ⟨p, hp, hvp⟩ := h v
      exact ⟨p, hp, (G.reindexEdges_reaches_iff e v p).mp hvp⟩
    · intro h v
      obtain ⟨p, hp, hvp⟩ := h v
      exact ⟨p, hp, (G.reindexEdges_reaches_iff e v p).mpr hvp⟩
  rw [hr]

end Theorie.Reseaux
