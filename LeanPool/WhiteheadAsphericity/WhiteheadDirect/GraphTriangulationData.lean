/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialSpace
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.EdgeMap

/-!
# A relative triangulation of a one-skeleton

Membership in the specified subset is detected by the vertices with
positive barycentric coordinates.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- A simplicial realization of a CW graph together with the vertex support of a selected subset. -/
structure GraphTriangulation (R : Set (EdgeMap.graph X)) where
  /-- The vertex index type of the triangulation. -/
  K : Type u
  /-- The face index type of the triangulation. -/
  L : Type u
  /-- The simplicial complex realizing the graph. -/
  D : Simplices K L
  small : ∀ l, (D.face l).card ≤ 2
  /-- The homeomorphism from the CW graph to the simplicial realization. -/
  e : EdgeMap.graph X ≃ₜ D.Space
  /-- The vertices whose support describes the selected subset of the graph. -/
  keep : Set K
  mem : ∀ y, y ∈ R ↔ ∀ i, e y ∈ D.star i → i ∈ keep

end WhiteheadDirect
