/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.CombSpace
public import LeanPool.TopologyByExample.Theorems.PathToArc
public import LeanPool.TopologyByExample.Theorems.RayExtensions

/-!
# The right-order real extension of the comb space

Applying `RayExtension` to `CombSpace` yields a ZFC example of a T₀, non-T₁, completely normal,
ultraconnected (hence strongly connected), arc-connected space that is not locally connected, not
biconnected, not scattered, and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The right-order real extension of the comb space. -/
abbrev RayExtensionComb : Type := RayExtension CombSpace

namespace RayExtensionComb

/-- `RayExtensionComb` is nonempty. -/
theorem nonempty : Nonempty RayExtensionComb := inferInstance

/-- `RayExtensionComb` is nontrivial. -/
theorem nontrivial : Nontrivial RayExtensionComb := inferInstance

/-- `RayExtensionComb` is T₀. -/
theorem t0Space : T0Space RayExtensionComb := inferInstance

/-- `RayExtensionComb` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace RayExtensionComb := inferInstance

/-- `RayExtensionComb` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace RayExtensionComb := inferInstance

/-- `RayExtensionComb` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace RayExtensionComb := by
  let _ : ArcConnectedSpace CombSpace := arcConnectedSpace_of_t2_pathPreconnected
  exact inferInstance

/-- `RayExtensionComb` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace RayExtensionComb := fun h ↦
  CombSpace.not_locallyConnectedSpace (RayExtension.locallyConnectedSpace_iff.1 h)

/-- `RayExtensionComb` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace RayExtensionComb :=
  RayExtension.not_biconnectedSpace

/-- `RayExtensionComb` is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace RayExtensionComb :=
  RayExtension.not_scatteredSpace

/-- `RayExtensionComb` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace RayExtensionComb :=
  RayExtension.not_countablyMetacompactSpace

end RayExtensionComb

end TopologyByExample
