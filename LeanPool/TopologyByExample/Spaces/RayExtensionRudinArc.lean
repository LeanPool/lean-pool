/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Theorems.RayExtensions

/-!
# The right-order real extension of Rudin's arc space

Applying `RayExtension` to `RudinArcSpace` yields a ZFC example of a T₀, non-T₁, normal,
non-completely-normal, ultraconnected (hence strongly connected), arc-connected, locally
arc-connected space that is not biconnected, not scattered, and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The right-order real extension of the complete arc space over Rudin's Dowker space. -/
abbrev RayExtensionRudinArc : Type := RayExtension RudinArcSpace

namespace RayExtensionRudinArc

/-- `RayExtensionRudinArc` is nonempty. -/
theorem nonempty : Nonempty RayExtensionRudinArc := inferInstance

/-- `RayExtensionRudinArc` is nontrivial. -/
theorem nontrivial : Nontrivial RayExtensionRudinArc := inferInstance

/-- `RayExtensionRudinArc` is T₀. -/
theorem t0Space : T0Space RayExtensionRudinArc := inferInstance

/-- `RayExtensionRudinArc` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace RayExtensionRudinArc := inferInstance

/-- `RayExtensionRudinArc` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace RayExtensionRudinArc := fun h ↦
  RudinArcSpace.not_completelyNormalSpace (RayExtension.completelyNormalSpace_iff.1 h)

/-- `RayExtensionRudinArc` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace RayExtensionRudinArc := inferInstance

/-- `RayExtensionRudinArc` is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace RayExtensionRudinArc := inferInstance

/-- `RayExtensionRudinArc` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace RayExtensionRudinArc :=
  RayExtension.not_biconnectedSpace

/-- `RayExtensionRudinArc` is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace RayExtensionRudinArc :=
  RayExtension.not_scatteredSpace

/-- `RayExtensionRudinArc` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace RayExtensionRudinArc :=
  RayExtension.not_countablyMetacompactSpace

end RayExtensionRudinArc

end TopologyByExample
