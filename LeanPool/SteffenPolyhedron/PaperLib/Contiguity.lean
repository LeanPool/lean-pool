/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/Contiguity.lean`.
Modified for Lean Pool: module paths; only the declarations used by `SteffenPolyhedron`
are kept. -/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Vertices and connectedness of simplicial complexes

A simplicial precomplex is finite when its active vertex set is finite and connected when
its active vertices form a nonempty set joined by edge paths.
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

/-! ### Vertices, finiteness, edge adjacency, and connectedness -/

section VerticesAndFiniteness

variable {α β : Type*} {K L : PreAbstractSimplicialComplex α}

/-- The set of active vertices of `K`, i.e., those `v : α` with `{v} ∈ K`. -/
def vertices (K : PreAbstractSimplicialComplex α) : Set α := {v | ({v} : Finset α) ∈ K}

@[simp, grind =] theorem mem_vertices {v : α} : v ∈ K.vertices ↔ ({v} : Finset α) ∈ K := Iff.rfl
/-- Every vertex appearing in a face of `K` belongs to `K.vertices`. -/
theorem mem_vertices_of_mem {σ : Finset α} {v : α} (hσ : σ ∈ K) (hv : v ∈ σ) :
    v ∈ K.vertices := singleton_mem_of_mem hσ hv

@[simp] theorem vertices_bot : (⊥ : PreAbstractSimplicialComplex α).vertices = ∅ := rfl
/-- A complex has no active vertices iff it is the empty complex `⊥`. -/
theorem vertices_eq_empty_iff : K.vertices = ∅ ↔ K = ⊥ := by
  refine ⟨fun h ↦ le_antisymm (fun σ hσ ↦ ?_) bot_le, fun h ↦ h ▸ vertices_bot⟩
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  have hv' : v ∈ K.vertices := mem_vertices_of_mem hσ hv
  rw [h] at hv'; exact False.elim hv'

/-- A complex has an active vertex iff it is nonempty (`K ≠ ⊥`). -/
theorem vertices_nonempty_iff : K.vertices.Nonempty ↔ K ≠ ⊥ := by
  rw [← Set.ne_empty_iff_nonempty, not_iff_not, vertices_eq_empty_iff]

/-- A pre-abstract simplicial complex is finite when its active vertex set is finite. -/
def IsFinite (K : PreAbstractSimplicialComplex α) : Prop := K.vertices.Finite

theorem isFinite_of_finite [Finite α] (K : PreAbstractSimplicialComplex α) : K.IsFinite :=
  Set.toFinite K.vertices

end VerticesAndFiniteness

section AdjAndConnected

variable {α β : Type*} [DecidableEq α] {K : PreAbstractSimplicialComplex α}

/-- Two vertices `u, v` are adjacent (or equal at an active vertex) in `K` when `{u, v} ∈ K`. -/
def Adj (K : PreAbstractSimplicialComplex α) (u v : α) : Prop := ({u, v} : Finset α) ∈ K

@[simp, grind =] theorem adj_iff {u v : α} : K.Adj u v ↔ ({u, v} : Finset α) ∈ K := Iff.rfl

/-- A complex is connected when it has an active vertex and any two active vertices are joined
by a finite edge path. -/
def IsConnected (K : PreAbstractSimplicialComplex α) : Prop :=
  K.vertices.Nonempty ∧ ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, Relation.ReflTransGen K.Adj u v

theorem isConnected_iff :
    K.IsConnected ↔
      K.vertices.Nonempty ∧
        ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, Relation.ReflTransGen K.Adj u v := Iff.rfl

theorem IsConnected.ne_bot (h : K.IsConnected) : K ≠ ⊥ := vertices_nonempty_iff.mp h.1

end AdjAndConnected

/-! ### Constant maps, preimage complexes, and agreement on active vertices -/

/-! ### Contiguity and contiguity classes -/

/-! ### Categorical products and pullbacks -/

/-! ### Strong homotopy equivalence and strong collapsibility -/

/-! ### Non-vacuity and separation witnesses on nontrivial carriers -/

end PreAbstractSimplicialComplex
