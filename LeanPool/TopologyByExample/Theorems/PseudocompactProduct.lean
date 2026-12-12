/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompactnessVariants
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Pseudocompactness with a compact factor

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A pseudocompact space times a compact space is pseudocompact. -/
theorem PseudocompactSpace.prod_of_compactSpace [PseudocompactSpace X] [CompactSpace Y] :
    PseudocompactSpace (X × Y) := by
  refine ⟨fun f => ?_⟩
  let g : C(X, ℝ) := ⟨fun x => ‖f.curry x‖, f.curry.continuous.norm⟩
  obtain ⟨M, hM⟩ := PseudocompactSpace.bddAbove_range g
  constructor
  · refine ⟨M, ?_⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ((f.curry x).apply_le_norm y).trans (hM (mem_range_self x))
  · refine ⟨-M, ?_⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact (neg_le_neg (hM (mem_range_self x))).trans ((f.curry x).neg_norm_le_apply y)

/-- A compact space times a pseudocompact space is pseudocompact. -/
theorem PseudocompactSpace.prod_of_compactSpace_left [CompactSpace X] [PseudocompactSpace Y] :
    PseudocompactSpace (X × Y) := by
  let := PseudocompactSpace.prod_of_compactSpace (X := Y) (Y := X)
  exact PseudocompactSpace.of_surjective continuous_swap (Homeomorph.prodComm Y X).surjective

end TopologyByExample
