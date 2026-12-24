/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Relabel
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphIndexSpace

/-!
# The original graph of a polygonal map

The numbering of the source vertices is shared by the graph and the
diagram. The starting points of oriented edges determine their ends.
-/

@[expose] public section

open Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m)

theorem graph_vertex (a : m.End) : (Relabel.graph P).vertex a = m.X.vertex a := by
  apply (Relabel.graph P).point_injective
  exact ((Relabel.graph P).starts a).symm.trans (P.src.starts a)

/-- Realize the source diagram's vertices and edges as its finite graph space. -/
def originalGraph : GraphSpace.{u} (Fin m.vertices) (Fin m.edges) m.X.vertex := by
  let G := (Relabel.graph P).toSpace m.sf
  exact {
    space := G.space
    point := G.point
    path := G.path
    zero e := (G.zero e).trans (congrArg G.point (P.graph_vertex (e, true)))
    one e := (G.one e).trans (congrArg G.point (P.graph_vertex (e, false)))
    pinj := G.pinj
    away := G.away
    disj := G.disj
    cover := G.cover }

end WhiteheadDirect.Model.Polygon
