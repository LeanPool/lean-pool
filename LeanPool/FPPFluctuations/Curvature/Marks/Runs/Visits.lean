/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Segments
import Mathlib.Data.List.FinRange
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! The layer-copy box visits of a walk, ordered by dart occurrence. -/

@[expose] public section

namespace FPPCurvature.ChannelWalk

open CurvatureVariance FPPLattice SimpleGraph

variable {u v : Vertex 1} (p : ChannelWalk u v)

/-- The layer-copy incidence test for one endpoint of a dart. -/
def visitsAtEndpoint (L : ℕ) (box : Set (Vertex 1)) (d : (latticeGraph 1).Dart) (z : Vertex 1) :
  Prop :=
  ¬ IsJoiningVertical L (tubesDartEdge d) ∧ z ∈ d.edge ∧ z ∈ box ∧
    ∃ e ∈ edgesWithin L box, layerOf L (tubesDartEdge d) = layerOf L e ∧ z ∈ (e : Sym2 (Vertex 1))

/-- The box visits, listed by dart position and by the endpoint visited. The vertex can repeat
when consecutive darts share a box vertex. -/
noncomputable def layerBoxVisits (L : ℕ) (box : Set (Vertex 1)) : List (Fin p.darts.length × Vertex
1) := by
  classical
  exact (List.finRange p.darts.length).flatMap fun i =>
    ([(i, (p.darts.get i).fst), (i, (p.darts.get i).snd)]).filter
      fun x => visitsAtEndpoint L box (p.darts.get i) x.2

theorem runs_mem_layerBoxVisits {L : ℕ} {box : Set (Vertex 1)} {i : Fin p.darts.length} {z : Vertex
1} :
    (i, z) ∈ p.layerBoxVisits L box ↔ visitsAtEndpoint L box (p.darts.get i) z := by
  simp only [layerBoxVisits, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨j, ⟨rfl, _⟩ | ⟨rfl, _⟩, h⟩ <;> exact h
  · intro h
    refine ⟨i, ?_, h⟩
    exact (Sym2.mem_iff.mp h.2.1).imp (fun he => ⟨rfl, he⟩) (fun he => ⟨rfl, he⟩)

theorem runs_visitsBox_iff_list {L : ℕ} {box : Set (Vertex 1)} :
    VisitsBox L box p ↔ ∃ x ∈ p.layerBoxVisits L box, True := by
  constructor
  · rintro ⟨d, hd, e, he, hj, hl, z, hz, hz', hbox⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    exact ⟨(⟨i, hi⟩, z), (p.runs_mem_layerBoxVisits).mpr ⟨hj, hz, hbox, e, he, hl, hz'⟩, trivial⟩
  · rintro ⟨⟨i, z⟩, hi, _⟩
    obtain ⟨hn, hz, hbox, e, he, hl, hz'⟩ := (p.runs_mem_layerBoxVisits).mp hi
    exact ⟨p.darts.get i, List.get_mem _ _, e, he, hn, hl, z, hz, hz', hbox⟩

theorem runs_layerBoxVisit_support {L : ℕ} {box : Set (Vertex 1)}
    {x : Fin p.darts.length × Vertex 1} (hx : x ∈ p.layerBoxVisits L box) :
    x.2 ∈ p.support ∧ x.2 ∈ box := by
  obtain ⟨i, z⟩ := x
  have h := (p.runs_mem_layerBoxVisits).mp hx
  refine ⟨?_, h.2.2.1⟩
  rcases Sym2.mem_iff.mp h.2.1 with h | h
  · exact h.symm ▸ p.dart_fst_mem_support_of_mem_darts (List.get_mem _ _)
  · exact h.symm ▸ p.dart_snd_mem_support_of_mem_darts (List.get_mem _ _)

end FPPCurvature.ChannelWalk
