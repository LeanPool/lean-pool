/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicRank
public import LeanPool.WhitneyTwoIsomorphism.Graphes.RootedForests
public import Mathlib.Data.Finset.Option

/-! # Indexed polar completion

Adding an edge preserves its identity even when another edge has the same
endpoints. The two reachability lemmas distinguish restrictions containing
that edge from restrictions omitting it. No embedding is assumed.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   The rank transport lemma comes from PolarTutte.lean. The entry is restricted to
   adding an indexed edge, incidence, restricted paths and rank transport. -/

@[expose] public section

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Add one indexed edge, directed from a to b, without changing vertices. -/
def Network.addPolarEdge (G : Network V E) (a b : V) : Network V (Option E) where
  tail := fun | none => a | some e => G.tail e
  head := fun | none => b | some e => G.head e

/-- The original incidence columns are unchanged. -/
theorem Network.incidence_addPolarEdge_some (G : Network V E) (a b : V)
    (R : Type*) [Ring R] (v : V) (e : E) :
    (G.addPolarEdge a b).incidence R v (some e) = G.incidence R v e := by
  rfl

/-- The extra column has the signs of the ordered pair of endpoints. -/
theorem Network.incidence_addPolarEdge_none (G : Network V E) (a b : V)
    (R : Type*) [Ring R] (v : V) :
    (G.addPolarEdge a b).incidence R v none =
      (by classical exact (if a = v then (1 : R) else 0) - (if b = v then 1 else 0)) := by
  classical
  rfl

/-- All paths using retained original edges lift to the completed restriction. -/
theorem Network.reaches_restrict_addPolarEdge_of_reaches (G : Network V E)
    (a b : V) (T : Finset (Option E)) {x y : V}
    (h : (G.restrictEdges T.eraseNone).Reaches x y) :
    ((G.addPolarEdge a b).restrictEdges T).Reaches x y := by
  apply (G.restrictEdges T.eraseNone).reaches_transfer_of_edgePaths
    ((G.addPolarEdge a b).restrictEdges T) _ h
  intro e
  exact Relation.ReflTransGen.single (Or.inl
    ⟨⟨some e.val, Finset.mem_eraseNone.mp e.property⟩, rfl, rfl⟩)

/-- Omitting the added edge gives exactly the original restricted reachability. -/
theorem Network.reaches_restrict_addPolarEdge_iff_of_not_mem (G : Network V E)
    (a b : V) (T : Finset (Option E)) (hn : none ∉ T) (x y : V) :
    ((G.addPolarEdge a b).restrictEdges T).Reaches x y ↔
      (G.restrictEdges T.eraseNone).Reaches x y := by
  constructor
  · intro h
    apply ((G.addPolarEdge a b).restrictEdges T).reaches_transfer_of_edgePaths
      (G.restrictEdges T.eraseNone) _ h
    rintro ⟨e, he⟩
    cases e with
    | none => exact (hn he).elim
    | some f =>
      exact Relation.ReflTransGen.single (Or.inl
        ⟨⟨f, Finset.mem_eraseNone.mpr he⟩, rfl, rfl⟩)
  · exact G.reaches_restrict_addPolarEdge_of_reaches a b T

/-- Lifting an indexed subset into the polar completion preserves rank. -/
theorem Network.edgeRank_addPolarEdge_map_some (G : Network V E)
    (a b : V) (S : Finset E) :
    (G.addPolarEdge a b).edgeRank (S.map Function.Embedding.some) = G.edgeRank S := by
  classical
  rw [(G.addPolarEdge a b).edgeRank_eq_span,G.edgeRank_eq_span]
  have h : (G.addPolarEdge a b).edgeColumnSpan ℚ (S.map Function.Embedding.some) =
      G.edgeColumnSpan ℚ S := by
    unfold Network.edgeColumnSpan
    apply congrArg (Submodule.span ℚ)
    ext x
    constructor
    · rintro ⟨e,rfl⟩
      obtain ⟨i,hi,he⟩ := Finset.mem_map.mp e.property
      refine ⟨⟨i,hi⟩,?_⟩
      change (G.incidence ℚ).col i = ((G.addPolarEdge a b).incidence ℚ).col e.val
      rw [← he]
      rfl
    · rintro ⟨e,rfl⟩
      exact ⟨⟨some e.val,Finset.mem_map.mpr ⟨e.val,e.property,rfl⟩⟩,rfl⟩
  rw [h]

end Theorie.Reseaux
