/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Theorems.RayExtensions
public import LeanPool.TopologyByExample.Theorems.UniformConeCompact
public import LeanPool.TopologyByExample.Theorems.UniformConeLocalProperties
public import LeanPool.TopologyByExample.Theorems.UniformConeTransfers

/-!
# The right-order real extension of the uniform-height cone over Bernstein's connected set

Applying `RayExtension` to `UniformCone BernsteinPlane.carrier` yields a ZFC example of a T₀,
non-T₁, completely normal, ultraconnected (hence strongly connected), arc-connected, locally
connected space that is not locally path connected, not biconnected, not scattered, and not
countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The right-order real extension of the uniform-height cone over Bernstein's connected set. -/
abbrev RayExtensionBernsteinCone : Type := RayExtension (UniformCone BernsteinPlane.carrier)

namespace RayExtensionBernsteinCone

private instance nonempty_bernstein : Nonempty BernsteinPlane.carrier :=
  BernsteinPlane.isConnected_carrier.nonempty.to_subtype

private instance nontrivial_cone : Nontrivial (UniformCone BernsteinPlane.carrier) :=
  UniformCone.nontrivial

private theorem metrizable_cone :
    TopologicalSpace.MetrizableSpace (UniformCone BernsteinPlane.carrier) :=
  UniformCone.metrizableSpace

/-- `RayExtensionBernsteinCone` is nonempty. -/
theorem nonempty : Nonempty RayExtensionBernsteinCone := inferInstance

/-- `RayExtensionBernsteinCone` is nontrivial. -/
theorem nontrivial : Nontrivial RayExtensionBernsteinCone := inferInstance

/-- `RayExtensionBernsteinCone` is T₀. -/
theorem t0Space : T0Space RayExtensionBernsteinCone := inferInstance

/-- `RayExtensionBernsteinCone` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace RayExtensionBernsteinCone := inferInstance

/-- `RayExtensionBernsteinCone` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace RayExtensionBernsteinCone := by
  let _ : TopologicalSpace.MetrizableSpace (UniformCone BernsteinPlane.carrier) := metrizable_cone
  exact inferInstance

/-- `RayExtensionBernsteinCone` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace RayExtensionBernsteinCone := by
  let _ : ArcConnectedSpace (UniformCone BernsteinPlane.carrier) :=
    UniformCone.arcConnectedSpace_any
  exact inferInstance

/-- `RayExtensionBernsteinCone` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace RayExtensionBernsteinCone := by
  let _ : LocallyConnectedSpace BernsteinPlane.carrier := BernsteinPlane.locallyConnectedSpace
  let _ : LocallyConnectedSpace (UniformCone BernsteinPlane.carrier) :=
    UniformCone.locallyConnectedSpace
  exact RayExtension.locallyConnectedSpace_iff.2 inferInstance

/-- `RayExtensionBernsteinCone` is not locally path connected. -/
theorem not_locallyPathConnectedSpace : ¬LocallyPathConnectedSpace RayExtensionBernsteinCone := by
  intro h
  let _ : LocallyPathConnectedSpace (UniformCone BernsteinPlane.carrier) :=
    RayExtension.locallyPathConnectedSpace_iff.1 h
  let _ : LocallyPathConnectedSpace BernsteinPlane.carrier :=
    UniformCone.locallyPathConnectedSpace_of
  let _ : TotallyPathDisconnectedSpace BernsteinPlane.carrier :=
    BernsteinPlane.totally_path_disconnected
  let _ : DiscreteTopology BernsteinPlane.carrier :=
    TotallyPathDisconnectedSpace.discreteTopology
  let _ : PreconnectedSpace BernsteinPlane.carrier :=
    Subtype.preconnectedSpace BernsteinPlane.isPreconnected_carrier
  have hsub : Subsingleton BernsteinPlane.carrier :=
    subsingleton_of_discreteTopology_of_preconnectedSpace
  obtain ⟨x, hx0, hx⟩ := BernsteinPlane.meets (BernsteinPlane.vertical 0)
  obtain ⟨y, hy1, hy⟩ := BernsteinPlane.meets (BernsteinPlane.vertical 1)
  have heq : (⟨x, hx⟩ : BernsteinPlane.carrier) = ⟨y, hy⟩ := hsub.elim _ _
  have hfst : x.1 = y.1 := congrArg (fun p : BernsteinPlane.carrier ↦ p.val.1) heq
  change x.1 = 0 at hx0
  change y.1 = 1 at hy1
  linarith

/-- `RayExtensionBernsteinCone` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace RayExtensionBernsteinCone :=
  RayExtension.not_biconnectedSpace

/-- `RayExtensionBernsteinCone` is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace RayExtensionBernsteinCone :=
  RayExtension.not_scatteredSpace

/-- `RayExtensionBernsteinCone` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace RayExtensionBernsteinCone :=
  RayExtension.not_countablyMetacompactSpace

end RayExtensionBernsteinCone

end TopologyByExample
