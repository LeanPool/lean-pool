/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.RayExtensions

/-!
# The reverse-natural extension of the first uncountable ordinal

Applying `ReverseNatExtension` to `OmegaOne` yields a ZFC example of a T₀, non-T₁, completely
normal, ultraconnected (hence strongly connected and path connected), scattered space that is not
arc connected, not locally connected, not biconnected, and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The reverse-natural extension of the first uncountable ordinal `ω₁`. -/
abbrev ReverseNatExtensionOmegaOne : Type := ReverseNatExtension OmegaOne

namespace ReverseNatExtensionOmegaOne

/-- `ReverseNatExtensionOmegaOne` is nonempty. -/
theorem nonempty : Nonempty ReverseNatExtensionOmegaOne := inferInstance

/-- `ReverseNatExtensionOmegaOne` is nontrivial. -/
theorem nontrivial : Nontrivial ReverseNatExtensionOmegaOne := inferInstance

/-- `ReverseNatExtensionOmegaOne` is T₀. -/
theorem t0Space : T0Space ReverseNatExtensionOmegaOne := inferInstance

/-- `ReverseNatExtensionOmegaOne` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace ReverseNatExtensionOmegaOne := inferInstance

/-- `ReverseNatExtensionOmegaOne` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace ReverseNatExtensionOmegaOne := inferInstance

/-- `ReverseNatExtensionOmegaOne` is scattered. -/
theorem scatteredSpace : ScatteredSpace ReverseNatExtensionOmegaOne := by
  let _ : ScatteredSpace OmegaOne := OmegaOne.scatteredSpace
  exact inferInstance

/-- `ReverseNatExtensionOmegaOne` is not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace ReverseNatExtensionOmegaOne :=
  ReverseNatExtension.not_arcConnectedSpace

/-- `ReverseNatExtensionOmegaOne` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace ReverseNatExtensionOmegaOne := by
  intro h
  let _ : LocallyConnectedSpace OmegaOne := ReverseNatExtension.locallyConnectedSpace_iff.1 h
  let _ : DiscreteTopology OmegaOne := discreteTopology_of_locallyConnectedSpace
  obtain ⟨b, hb⟩ := OmegaOne.bddAbove_of_isClosed isClosed_univ (fun x _ ↦ isOpen_discrete {x})
  obtain ⟨y, hy⟩ := exists_gt b
  exact (hy.trans_le (hb (Set.mem_univ y))).false

/-- `ReverseNatExtensionOmegaOne` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace ReverseNatExtensionOmegaOne :=
  ReverseNatExtension.not_biconnectedSpace

/-- `ReverseNatExtensionOmegaOne` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace ReverseNatExtensionOmegaOne :=
  ReverseNatExtension.not_countablyMetacompactSpace

end ReverseNatExtensionOmegaOne

end TopologyByExample
