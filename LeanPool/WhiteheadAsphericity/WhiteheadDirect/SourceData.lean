/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.OrientedEdge
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Model

/-!
# Reading the edges and corners of the source
-/
@[expose] public section

open Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

/-- A source edge together with a choice of orientation. -/
abbrev End (m : Model) := Fin m.edges × Bool

/-- Traverse the characteristic path of the specified oriented source edge. -/
def walk (m : Model) (edge : Fin m.edges ≃ RelCWComplex.cell m.src.carrier 1)
    (a : m.End) : C(I, m.src.carrier) :=
  letI := m.src.internal
  EdgeMap.oriented (X := m.src.carrier) (edge a.1) a.2

/-- The edge indexing and path labels used to mark the source of the diagram. -/
structure SourceData (m : Model.{u}) where
  /-- Identify the source edge indices with the one-cells. -/
  edge : Fin m.edges ≃ RelCWComplex.cell m.src.carrier 1
  /-- The target path read at each oriented direction. -/
  label : Fin m.dirs → C(I, m.tgt.carrier)
  starts : ∀ a, m.walk edge a 0 = m.vertexPoint (m.X.vertex a)
  reads : ∀ a t, m.f (m.walk edge a t) = label (m.X.label a) t
  incidence : letI := m.src.internal
    ∀ (j : RelCWComplex.cell (Set.univ : Set m.src.carrier) 2) (e : Fin m.edges),
    ¬ Disjoint (RelCWComplex.cellFrontier 2 j) (RelCWComplex.openCell (C := (Set.univ : Set
      m.src.carrier)) 1 (edge e)) →
      m.disks.Uses e

end WhiteheadDirect.Model
