/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Vertex boundaries and vertex connectivity

The graph induced on the retained vertices uses Mathlib's subtype and
connected components. The ambient vertex set of a component is its image
under the subtype inclusion. No planarity hypothesis is imposed.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {V : Type*} (G : SimpleGraph V)

/-- The external vertex boundary of a set, not its edge cut. -/
def vertexBoundary (C : Set V) : Set V :=
  {v | v ∉ C ∧ ∃ c ∈ C, G.Adj c v}

theorem mem_vertexBoundary {C : Set V} {v : V} :
    v ∈ vertexBoundary G C ↔ v ∉ C ∧ ∃ c ∈ C, G.Adj c v := Iff.rfl

theorem vertexBoundary_disjoint (C : Set V) :
    Disjoint C (vertexBoundary G C) := by
  refine Set.disjoint_left.mpr ?_
  intro v hv hB
  exact ((mem_vertexBoundary G).mp hB).1 hv

theorem vertexBoundary_subset_iff {C S : Set V} :
    vertexBoundary G C ⊆ S ↔
      ∀ u v : V, u ∈ C → v ∉ C → G.Adj u v → v ∈ S := by
  constructor
  · intro h u v hu hv huv
    exact h ((mem_vertexBoundary G).mpr ⟨hv, u, hu, huv⟩)
  · intro h v hv
    obtain ⟨hn, u, hu, huv⟩ := (mem_vertexBoundary G).mp hv
    exact h u v hu hn huv

/-- The support of an induced-graph component, viewed in the ambient type. -/
def componentVertices (S : Set V) (C : (G.induce S).ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

theorem mem_componentVertices_iff {S : Set V}
    {C : (G.induce S).ConnectedComponent} {v : V} :
    v ∈ componentVertices G S C ↔
      ∃ hv : v ∈ S, (⟨v, hv⟩ : S) ∈ C.supp := by
  constructor
  · rintro ⟨⟨w, hw⟩, hC, rfl⟩
    exact ⟨hw, hC⟩
  · rintro ⟨hv, hC⟩
    exact ⟨⟨v, hv⟩, hC, rfl⟩

theorem componentVertices_subset (S : Set V)
    (C : (G.induce S).ConnectedComponent) :
    componentVertices G S C ⊆ S := by
  intro v hv
  obtain ⟨h, _⟩ := (mem_componentVertices_iff G).mp hv
  exact h

theorem componentVertices_nonempty (S : Set V)
    (C : (G.induce S).ConnectedComponent) :
    (componentVertices G S C).Nonempty := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  exact ⟨v.val, ⟨v, hv, rfl⟩⟩

theorem componentVertices_disjoint {S : Set V}
    {C D : (G.induce S).ConnectedComponent} (hCD : C ≠ D) :
    Disjoint (componentVertices G S C) (componentVertices G S D) := by
  refine Set.disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨hvS, hvC⟩ := (mem_componentVertices_iff G).mp hv
  obtain ⟨hwS, hwD⟩ := (mem_componentVertices_iff G).mp hw
  have hwD' : (⟨v, hvS⟩ : S) ∈ D.supp := hwD
  exact hCD (SimpleGraph.ConnectedComponent.eq_of_common_vertex hvC hwD')

/-- An induced component can only meet an external neighbor among the
vertices that were not retained. -/
theorem vertexBoundary_componentVertices_subset (S : Set V)
    (C : (G.induce S).ConnectedComponent) :
    vertexBoundary G (componentVertices G S C) ⊆ Sᶜ := by
  intro v hv
  obtain ⟨hn, c, hc, hcv⟩ := (mem_vertexBoundary G).mp hv
  change v ∉ S
  intro hvS
  obtain ⟨hcS, hcC⟩ := (mem_componentVertices_iff G).mp hc
  have hAdj : (G.induce S).Adj (⟨c, hcS⟩ : S) ⟨v, hvS⟩ := hcv
  have hvC := (C.mem_supp_congr_adj hAdj).mp hcC
  exact hn ((mem_componentVertices_iff G).mpr ⟨hvS, hvC⟩)

/-- In a finite graph, vertex k-connectivity means more than k vertices
and connectivity after deletion of any strictly fewer than k vertices.
The convention at k = 0 requires a nonempty finite vertex type.
`Nat.card` is zero on infinite types, which are excluded here. -/
def IsVertexConnected (k : ℕ) : Prop :=
  k < Nat.card V ∧
    ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

theorem isVertexConnected_mono {k l : ℕ} (hkl : k ≤ l)
    (h : IsVertexConnected G l) : IsVertexConnected G k := by
  exact ⟨lt_of_le_of_lt hkl h.1, fun S hS => h.2 S (lt_of_lt_of_le hS hkl)⟩

end Theorie.Reseaux
