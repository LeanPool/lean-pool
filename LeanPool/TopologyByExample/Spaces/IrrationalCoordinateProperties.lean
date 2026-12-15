/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.IrrationalCoordinateCategory
public import LeanPool.TopologyByExample.Theorems.CardinalityBounds

/-!
# Cardinality of the irrational-coordinate plane

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace Cardinal
namespace TopologyByExample.IrrationalCoordinatePlane

/-- Fixing an irrational coordinate embeds a real line in the underlying set. -/
theorem exists_injective_real :
    ∃ f : ℝ → IrrationalCoordinatePlane, Function.Injective f := by
  obtain ⟨a, ha, _⟩ := exists_irrational_btwn (show (0 : ℝ) < 1 by norm_num)
  refine ⟨fun r ↦ ⟨(a, r), Or.inl ha⟩, ?_⟩
  intro r s hrs
  exact congrArg (fun p : IrrationalCoordinatePlane ↦ p.val.2) hrs

/-- The plane has at least two points. -/
instance : Nontrivial IrrationalCoordinatePlane := by
  obtain ⟨f, hf⟩ := exists_injective_real
  exact hf.nontrivial

/-- The plane has cardinality continuum. -/
theorem cardinalityContinuum : CardinalityContinuum IrrationalCoordinatePlane := by
  apply le_antisymm cardinal_mk_le_continuum_of_secondCountable_t0
  obtain ⟨f, hf⟩ := exists_injective_real
  simpa only [mk_real] using mk_le_of_injective hf

end TopologyByExample.IrrationalCoordinatePlane
