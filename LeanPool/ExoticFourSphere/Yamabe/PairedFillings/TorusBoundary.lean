/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Rn.Coordinates
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Boundary
public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.ManifoldOrientation
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Identification
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Basic

/-! Two oriented four-manifolds obtained by filling the same torus boundary. -/

@[expose] public section

noncomputable section

namespace ExoticFourSphere.Yamabe

open Manifolds TorusCap

/-- Each filling glues the exterior to the disk bundle at the prescribed slope.
`PairedFillings.Compatible` imposes the collar and orientation conditions. -/
structure PairedFillings where
  /-- Exterior of `PairedFillings`, of type `MeasuredManifold.{0} (Rn 4)`. -/
  exterior : MeasuredManifold.{0} (Rn 4)
  /-- Filling of `PairedFillings`, of type `Slope → MeasuredManifold.{0} (Rn 4)`. -/
  filling : Slope → MeasuredManifold.{0} (Rn 4)
  /-- Exterior orientation of `PairedFillings`, of type `Orientation exterior`. -/
  exteriorOrientation : Orientation exterior
  /-- Orientation in the form `∀ p, Orientation (filling p)`. -/
  orientation : ∀ p, Orientation (filling p)
  /-- Exterior collar of `PairedFillings`, of type `Tube exterior Tor3`. -/
  exteriorCollar : Tube exterior Tor3
  /-- The glue of `PairedFillings`, with type `Glue exterior DiskBundle (filling p) Tor3`. -/
  glue (p : Slope) : Glue exterior DiskBundle (filling p) Tor3
  compact_exterior : CompactSpace exterior
  connected_exterior : ConnectedSpace exterior
  boundary_charts : HasBoundaryCharts exterior ⊤
  compact (p : Slope) : CompactSpace (filling p)
  connected (p : Slope) : ConnectedSpace (filling p)
  boundaryless (p : Slope) : Boundaryless (filling p)

attribute [instance] PairedFillings.compact_exterior PairedFillings.connected_exterior
  PairedFillings.boundary_charts PairedFillings.compact PairedFillings.connected
    PairedFillings.boundaryless

end ExoticFourSphere.Yamabe
