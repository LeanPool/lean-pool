/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Theorems.RayExtensions

/-!
# The reverse-natural extension of Bernstein's connected set

Applying `ReverseNatExtension` to `BernsteinPlane.carrier` yields a ZFC example of a T₀, non-T₁,
completely normal, ultraconnected (hence strongly connected and path connected), locally connected
space that is not arc connected, not locally path connected, not biconnected, not scattered, and
not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The reverse-natural extension of Bernstein's connected set. -/
abbrev ReverseNatExtensionBernstein : Type := ReverseNatExtension BernsteinPlane.carrier

namespace ReverseNatExtensionBernstein

/-- `ReverseNatExtensionBernstein` is nonempty. -/
theorem nonempty : Nonempty ReverseNatExtensionBernstein := inferInstance

/-- `ReverseNatExtensionBernstein` is nontrivial. -/
theorem nontrivial : Nontrivial ReverseNatExtensionBernstein := inferInstance

/-- `ReverseNatExtensionBernstein` is T₀. -/
theorem t0Space : T0Space ReverseNatExtensionBernstein := inferInstance

/-- `ReverseNatExtensionBernstein` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace ReverseNatExtensionBernstein := inferInstance

/-- `ReverseNatExtensionBernstein` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace ReverseNatExtensionBernstein := inferInstance

/-- `ReverseNatExtensionBernstein` is not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace ReverseNatExtensionBernstein := by
  let _ : TotallyPathDisconnectedSpace BernsteinPlane.carrier :=
    BernsteinPlane.totally_path_disconnected
  exact ReverseNatExtension.not_arcConnectedSpace

/-- `ReverseNatExtensionBernstein` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace ReverseNatExtensionBernstein := by
  let _ : LocallyConnectedSpace BernsteinPlane.carrier := BernsteinPlane.locallyConnectedSpace
  exact ReverseNatExtension.locallyConnectedSpace_iff.2 inferInstance

/-- `ReverseNatExtensionBernstein` is not locally path connected. -/
theorem not_locallyPathConnectedSpace :
    ¬LocallyPathConnectedSpace ReverseNatExtensionBernstein := by
  intro h
  let _ : LocallyPathConnectedSpace BernsteinPlane.carrier :=
    ReverseNatExtension.locallyPathConnectedSpace_iff.1 h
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

/-- `ReverseNatExtensionBernstein` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace ReverseNatExtensionBernstein :=
  ReverseNatExtension.not_biconnectedSpace

/-- `ReverseNatExtensionBernstein` is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace ReverseNatExtensionBernstein := by
  intro h
  let _ : ScatteredSpace BernsteinPlane.carrier := ReverseNatExtension.scatteredSpace_iff.1 h
  let _ : TotallyDisconnectedSpace BernsteinPlane.carrier := inferInstance
  let _ : PreconnectedSpace BernsteinPlane.carrier :=
    Subtype.preconnectedSpace BernsteinPlane.isPreconnected_carrier
  have hsub : Subsingleton BernsteinPlane.carrier :=
    subsingleton_of_preconnected_totallyDisconnected
  obtain ⟨x, hx0, hx⟩ := BernsteinPlane.meets (BernsteinPlane.vertical 0)
  obtain ⟨y, hy1, hy⟩ := BernsteinPlane.meets (BernsteinPlane.vertical 1)
  have heq : (⟨x, hx⟩ : BernsteinPlane.carrier) = ⟨y, hy⟩ := hsub.elim _ _
  have hfst : x.1 = y.1 := congrArg (fun p : BernsteinPlane.carrier ↦ p.val.1) heq
  change x.1 = 0 at hx0
  change y.1 = 1 at hy1
  linarith

/-- `ReverseNatExtensionBernstein` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace ReverseNatExtensionBernstein :=
  ReverseNatExtension.not_countablyMetacompactSpace

end ReverseNatExtensionBernstein

end TopologyByExample
