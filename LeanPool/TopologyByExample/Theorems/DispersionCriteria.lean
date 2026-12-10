/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan

/-!
# Dispersion points in T₁ spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample

/-- A T₁ space with a dispersion point is totally path disconnected. -/
theorem totallyPathDisconnectedSpace_of_t1Space_of_hasDispersionPoint
    {X : Type*} [TopologicalSpace X] [T1Space X] [HasDispersionPoint X] :
    TotallyPathDisconnectedSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  exact totallyPathDisconnectedSpace_of_isTotallyDisconnected_compl p hp

end TopologyByExample
