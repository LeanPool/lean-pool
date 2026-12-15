/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.RightOrderTopologies
public import LeanPool.TopologyByExample.Theorems.ArcSubspaceTools
public import LeanPool.TopologyByExample.Theorems.ArcConnectedExamples

/-!
# Arcs in the right-ray topology on the real line

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.RightRayArcs

/-- Every open subset of the right-ray real line is arc connected. -/
theorem open_arc {U : Set (WithUpper ℝ)} (hU : IsOpen U) : ArcConnectedSpace U := by
  let V : Set ℝ := WithUpper.toUpper ⁻¹' U
  have hv : IsUpperSet V := fun x y hxy hx ↦
    Topology.IsUpper.isUpperSet_of_isOpen hU hxy hx
  have ha : ArcConnectedSpace V := arcConnectedSpace_of_convex hv.ordConnected.convex
  have he : WithUpper.toUpper '' V = U :=
    image_preimage_eq _ WithUpper.toUpper.surjective
  rw [← he]
  exact arcConnectedSpace_image_of_continuousOn WithUpper.continuous_toUpper.continuousOn
    WithUpper.toUpper.injective.injOn ha

/-- The right-ray real line is arc connected. -/
theorem arc : ArcConnectedSpace (WithUpper ℝ) :=
  (Homeomorph.arcConnectedSpace_iff (Homeomorph.Set.univ _)).mp (open_arc isOpen_univ)

/-- The right-ray real line is locally arc connected. -/
theorem local_arc : LocallyArcConnectedSpace (WithUpper ℝ) :=
  ⟨fun _ U hU hx ↦ ⟨U, hU, hx, Subset.rfl, open_arc hU⟩⟩

end TopologyByExample.RightRayArcs
