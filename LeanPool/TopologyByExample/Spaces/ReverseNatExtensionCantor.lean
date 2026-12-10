/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Metrizable.Urysohn
public import LeanPool.TopologyByExample.Operators.CountablePower
public import LeanPool.TopologyByExample.Theorems.RayExtensions

/-!
# The reverse-natural extension of the Cantor set

Applying `ReverseNatExtension` to `ℕ → Bool` yields a ZFC example of a T₀, non-T₁, completely
normal, ultraconnected (hence strongly connected and path connected) space that is not arc
connected, not locally connected, not biconnected, not scattered, and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The reverse-natural extension of the Cantor set. -/
abbrev ReverseNatExtensionCantor : Type := ReverseNatExtension (ℕ → Bool)

namespace ReverseNatExtensionCantor

/-- `ReverseNatExtensionCantor` is nonempty. -/
theorem nonempty : Nonempty ReverseNatExtensionCantor := inferInstance

/-- `ReverseNatExtensionCantor` is nontrivial. -/
theorem nontrivial : Nontrivial ReverseNatExtensionCantor := inferInstance

/-- `ReverseNatExtensionCantor` is T₀. -/
theorem t0Space : T0Space ReverseNatExtensionCantor := inferInstance

/-- `ReverseNatExtensionCantor` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace ReverseNatExtensionCantor := inferInstance

/-- `ReverseNatExtensionCantor` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace ReverseNatExtensionCantor := by
  let _ : TopologicalSpace.MetrizableSpace (ℕ → Bool) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (ℕ → Bool)
  exact inferInstance

/-- `ReverseNatExtensionCantor` is not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace ReverseNatExtensionCantor :=
  ReverseNatExtension.not_arcConnectedSpace

/-- `ReverseNatExtensionCantor` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace ReverseNatExtensionCantor := fun h ↦ by
  have hpre : PreconnectedSpace Bool :=
    (locallyConnectedSpace_pi_nat_iff.1 (ReverseNatExtension.locallyConnectedSpace_iff.1 h)).2
  exact not_subsingleton Bool subsingleton_of_discreteTopology_of_preconnectedSpace

/-- `ReverseNatExtensionCantor` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace ReverseNatExtensionCantor :=
  ReverseNatExtension.not_biconnectedSpace

/-- `ReverseNatExtensionCantor` is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace ReverseNatExtensionCantor := fun h ↦
  not_subsingleton Bool (scatteredSpace_pi_nat_iff.1 (ReverseNatExtension.scatteredSpace_iff.1 h))

/-- `ReverseNatExtensionCantor` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace ReverseNatExtensionCantor :=
  ReverseNatExtension.not_countablyMetacompactSpace

end ReverseNatExtensionCantor

end TopologyByExample
