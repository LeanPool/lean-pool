/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpace
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CollapseCharts
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCells
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PeriodArcs
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.EdgeMap

/-!
# Attaching disks to a parametrized graph

The vertex, edge and disk charts must agree with the given data.
-/

@[expose] public section

open Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

namespace GraphSpace

attribute [local instance] Stage.internal

variable {V E : Type} {v : E × Bool → V}

/-- A finite CW realization obtained by attaching two-disks along loops in a graph. -/
structure Attached (G : GraphSpace.{u} V E v) {J : Type} (r : J → C(Period.S, G.space)) where
  /-- The CW stage produced by the disk attachment. -/
  stage : Stage.{u}
  finite : CWComplex.Finite stage.carrier
  /-- The disk-attachment presentation of the stage. -/
  disks : Attachment stage.carrier J 2
  /-- Identify the graph with the lower part of the disk attachment. -/
  base : G.space ≃ₜ disks.lower
  /-- Index the zero-cells by the original graph vertices. -/
  vertices : V ≃ RelCWComplex.cell stage.carrier 0
  /-- Index the one-cells by the original graph edges. -/
  edges : E ≃ RelCWComplex.cell stage.carrier 1
  /-- Index the two-cells by the specified attaching maps. -/
  faces : J ≃ RelCWComplex.cell stage.carrier 2
  attach : ∀ j z, Cells.attach disks j z = base (r j z)
  point : ∀ i, (EdgeMap.point (vertices i)).val = (base (G.point i)).val
  path : ∀ e t, (EdgeMap.path (edges e) t).val = (base (G.path e t)).val
  chart : ∀ j z, Model.Polygon.chart stage (faces j) z = disks.chart j z

end GraphSpace
end WhiteheadDirect
