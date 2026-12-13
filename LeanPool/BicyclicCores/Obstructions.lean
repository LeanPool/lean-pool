/-
Copyright (c) 2026 buncho fais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: buncho fais
-/

module

public import LeanPool.BicyclicCores.ShapePaths

/-!
# Three obstructions to the edge bound on every finite subgraph

The ambient simple graph may be infinite. A copy preserves edges and can omit
other edges among its image vertices. All three shapes retain their actual paths.
-/

@[expose] public section

namespace BicyclicCores

open SimpleGraph

variable {V : Type} (G : SimpleGraph V)

/-- Each finite subgraph of `G` has at most as many edges as vertices.
This is the edge-count characterization of a pseudoforest. -/
def AllSubgraphsSparse : Prop :=
  ∀ (W : Type) [Finite W] (H : SimpleGraph W), Copy H G → Nat.card H.edgeSet ≤ Nat.card W

/-- The graph contains a figure eight, a theta or a dumbbell as a subgraph.
Each of the three can have arbitrary path lengths compatible with simplicity. -/
def ContainsBicycle : Prop :=
  ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W), Nonempty (Copy H G) ∧
    (Nonempty (FigureEight H) ∨ Nonempty (Theta H) ∨ Nonempty (Dumbbell H))

/-- A strict edge excess in a finite graph produces an explicit obstruction. -/
theorem containsBicycle_of_excess [Finite V] (h : Nat.card V < Nat.card G.edgeSet) :
    ContainsBicycle G := by
  obtain ⟨C⟩ := CoreReduction.exists_bicyclic_core G h
  exact ⟨C.Vertex, C.finite_vertex, C.graph, ⟨C.inclusion⟩, C.classify⟩

/-- The edge bound holds for every finite subgraph precisely when the three
bicyclic shapes are absent. -/
theorem allSubgraphsSparse_iff : AllSubgraphsSparse G ↔ ¬ ContainsBicycle G := by
  constructor
  · rintro sparse ⟨W, fin, H, ⟨f⟩, shape⟩
    have bound := sparse W H f
    have count : Nat.card H.edgeSet = Nat.card W + 1 := by
      rcases shape with F | T | D
      · exact F.elim fun witness => witness.edge_count
      · exact T.elim fun witness => witness.edge_count
      · exact D.elim fun witness => witness.edge_count
    rw [count] at bound
    exact Nat.not_succ_le_self _ bound
  · intro absent W _ H f
    apply Nat.le_of_not_gt
    intro excess
    obtain ⟨U, fin, K, ⟨g⟩, shape⟩ := containsBicycle_of_excess H excess
    exact absent ⟨U, fin, K, ⟨f.comp g⟩, shape⟩

end BicyclicCores
