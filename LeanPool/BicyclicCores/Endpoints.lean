/-
Copyright (c) 2026 buncho fais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: buncho fais
-/

module

public import LeanPool.BicyclicCores.Obstructions
import Mathlib.Combinatorics.Hall.Basic

/-!
# Distinct endpoints for the edges of a simple graph

The Hall inequalities for edge endpoints follow from the edge bounds for induced subgraphs.
-/

@[expose] public section

namespace BicyclicCores

open SimpleGraph

variable {V : Type} (G : SimpleGraph V)

private theorem endpoint_hall [DecidableEq V] (sparse : AllSubgraphsSparse G)
    (s : Finset G.edgeSet) : s.card ≤ (s.biUnion fun e => e.val.toFinset).card := by
  let U := s.biUnion fun e => e.val.toFinset
  let H := G.induce (U : Set V)
  let inclusion := Copy.induce G (U : Set V)
  have liftEdge (e : ↥s) : ∃ d : H.edgeSet, inclusion.mapEdgeSet d = e.val := by
    obtain ⟨⟨⟨x, y⟩, hxy⟩, he⟩ := e
    have hx : x ∈ U := Finset.mem_biUnion.mpr
      ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
    have hy : y ∈ U := Finset.mem_biUnion.mpr
      ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩
    exact ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩, rfl⟩
  choose f hf using liftEdge
  have inj : Function.Injective f := fun e d h =>
    Subtype.ext ((hf e).symm.trans ((congrArg inclusion.mapEdgeSet h).trans (hf d)))
  have bound := (Nat.card_le_card_of_injective f inj).trans (sparse _ H inclusion)
  change Nat.card ↥s ≤ Nat.card ↥U at bound
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

/-- Distinct incident representatives restrict to copies of finite graphs. -/
theorem allSubgraphsSparse_of_endpoints (f : G.edgeSet → V) (inj : Function.Injective f)
    (hf : ∀ e, f e ∈ e.val) : AllSubgraphsSparse G := by
  intro W _ H c
  have pull (d : H.edgeSet) : ∃ w, c w = f (c.mapEdgeSet d) := by
    have h : f (c.mapEdgeSet d) ∈ Sym2.map c d.val := hf _
    obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp h
    exact ⟨w, hw⟩
  choose g hg using pull
  refine Nat.card_le_card_of_injective g ?_
  intro d e h
  exact c.mapEdgeSet.injective (inj ((hg d).symm.trans ((congrArg c h).trans (hg e))))

/-- Hall's theorem characterizes sparse graphs by injective endpoint selections. -/
theorem allSubgraphsSparse_iff_endpoints :
    AllSubgraphsSparse G ↔ ∃ f : G.edgeSet → V, Function.Injective f ∧ ∀ e, f e ∈ e.val := by
  classical
  constructor
  · intro h
    obtain ⟨f, inj, hf⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun e : G.edgeSet => e.val.toFinset)).mp (endpoint_hall G h)
    exact ⟨f, inj, fun e => Sym2.mem_toFinset.mp (hf e)⟩
  · rintro ⟨f, inj, hf⟩
    exact allSubgraphsSparse_of_endpoints G f inj hf

/-- A graph admits distinct endpoint choices exactly when it contains
no figure eight, theta or dumbbell. -/
theorem not_containsBicycle_iff_endpoints :
    ¬ ContainsBicycle G ↔ ∃ f : G.edgeSet → V, Function.Injective f ∧ ∀ e, f e ∈ e.val :=
  (allSubgraphsSparse_iff G).symm.trans (allSubgraphsSparse_iff_endpoints G)

end BicyclicCores
